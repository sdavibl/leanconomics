/-
`H79-R1` — feasibility check of the route used by the reference.

The bounded-regime proof of R1 in the reference (`aux_r1_dominates_of_routeFacts`) needs the fact
`GeneralSignalModel.auxR1RouteF a`: for every `m` and `ρ > 0`, the marginal utility of wealth
`∂H/∂w (w, b)` is bounded uniformly over `w ∈ [c, m]` and over the actions `b ≥ a + ρ`.

This file shows, with a concrete model, that `RouteF` does **not** follow from the hypotheses
of R1 that involve only the agent's utility `H` and the action set `A`:
`AgentRiskAverse`, `MarginalDisutilityPos`, `IsPreconnected A` and `a ∈ interior A`.

    H(w, b) = −exp(b·(1 − w)) − b,   A = (1, ∞),   a = 2,   c = 0.

* `∂²H/∂w² = −b²·exp(b(1 − w)) < 0`               (strictly concave in wealth);
* `∂H/∂b = −(1 − w)·exp(b(1 − w)) − 1 < 0` on `A`  (strictly increasing disutility of effort);
* `∂H/∂w (1, b) = b`, unbounded as `b → ∞`         (so `RouteF` fails with `m = 1`, `ρ = 1`).

Scope: this is **not** a counterexample to R1. It only shows that the route `RouteF` must be
replaced in the case where `A` is not bounded above (debt `gap_farActions` in `H79R1.lean`).
The fields `ν`, `f`, `fa`, `faa`, `G`, `d`, `Hbar` of the model are placeholders, and they are
irrelevant to the four properties checked.
-/
import Papers.Holmstrom1979.NonseparableBestResponse

open Set

namespace HolmstromProofs.H79R1RouteF

open Papers.Holmstrom1979

/-- The agent's utility of the example: `H(w, b) = −exp(b·(1 − w)) − b`. -/
noncomputable def exH (w b : ℝ) : ℝ := -Real.exp (b * (1 - w)) - b

/-- The example model (only `A`, `H` and `c` matter). -/
noncomputable def exModel : GeneralSignalModel Unit where
  A := Ioi 1
  ν := 0
  H := exH
  G := fun w => w
  f := fun _ _ _ => 0
  fa := fun _ _ _ => 0
  faa := fun _ _ _ => 0
  c := 0
  d := 0
  Hbar := 0

/-! ### Derivatives of `H` -/

lemma exH_hasDerivAt_w (b w : ℝ) :
    HasDerivAt (fun w => exH w b) (b * Real.exp (b * (1 - w))) w := by
  have h := (((hasDerivAt_id' w).const_sub 1).const_mul b).exp.neg.sub_const b
  exact h.congr_deriv (by ring)

lemma exH_deriv_w (b : ℝ) : deriv (fun w => exH w b) = fun w => b * Real.exp (b * (1 - w)) :=
  funext fun w => (exH_hasDerivAt_w b w).deriv

lemma exH_hasDerivAt_ww (b w : ℝ) :
    HasDerivAt (fun w => b * Real.exp (b * (1 - w))) (-(b ^ 2 * Real.exp (b * (1 - w)))) w := by
  have h := (((hasDerivAt_id' w).const_sub 1).const_mul b).exp.const_mul b
  exact h.congr_deriv (by ring)

lemma exH_hasDerivAt_b (w b : ℝ) :
    HasDerivAt (fun b' => exH w b') (-(Real.exp (b * (1 - w)) * (1 - w)) - 1) b := by
  have h := (((hasDerivAt_id' b).mul_const (1 - w)).exp.neg).sub (hasDerivAt_id' b)
  exact h.congr_deriv (by ring)

/-- `∂H/∂b < 0` for `b > 1`: for `w ≤ 1` it is immediate; for `w > 1`, with `u = w − 1`,
`u·e^{−bu} < 1` because `e^{bu} ≥ 1 + bu > u`. -/
lemma exH_deriv_b_neg {b : ℝ} (hb : 1 < b) (w : ℝ) :
    -(Real.exp (b * (1 - w)) * (1 - w)) - 1 < 0 := by
  have he := Real.exp_pos (b * (1 - w))
  rcases le_or_gt w 1 with hw | hw
  · nlinarith [mul_nonneg he.le (sub_nonneg.2 hw)]
  · have hprod : Real.exp (b * (1 - w)) * Real.exp (b * (w - 1)) = 1 := by
      rw [← Real.exp_add, show b * (1 - w) + b * (w - 1) = 0 by ring, Real.exp_zero]
    have hge := Real.add_one_le_exp (b * (w - 1))
    have hlt : w - 1 < Real.exp (b * (w - 1)) := by
      nlinarith [mul_pos (sub_pos.2 hb) (sub_pos.2 hw)]
    have hmul := mul_lt_mul_of_pos_left hlt he
    nlinarith [hmul, hprod]

/-! ### The four properties -/

lemma exModel_agentRiskAverse : exModel.AgentRiskAverse := by
  intro b hb
  have hb1 : (1 : ℝ) < b := hb
  have hb0 : 0 < b := lt_trans one_pos hb1
  refine ⟨fun w => (exH_hasDerivAt_w b w).differentiableAt, ?_, fun w => ?_⟩
  · show Differentiable ℝ (deriv (fun w => exH w b))
    rw [exH_deriv_w]
    exact fun w => (exH_hasDerivAt_ww b w).differentiableAt
  · show deriv (deriv (fun w => exH w b)) w < 0
    rw [exH_deriv_w, (exH_hasDerivAt_ww b w).deriv]
    exact neg_lt_zero.mpr (mul_pos (pow_pos hb0 2) (Real.exp_pos _))

lemma exModel_marginalDisutilityPos : exModel.MarginalDisutilityPos := by
  intro w b hb
  have hb1 : (1 : ℝ) < b := hb
  have hd := exH_hasDerivAt_b w b
  have hU : UniqueDiffWithinAt ℝ (Ioi (1 : ℝ)) b :=
    uniqueDiffWithinAt_of_mem_nhds (Ioi_mem_nhds hb1)
  refine ⟨hd.differentiableAt.differentiableWithinAt, ?_⟩
  show derivWithin (fun b' => exH w b') (Ioi 1) b < 0
  rw [hd.hasDerivWithinAt.derivWithin hU]
  exact exH_deriv_b_neg hb1 w

lemma exModel_isPreconnected : IsPreconnected exModel.A := isPreconnected_Ioi

lemma exModel_two_mem_interior : (2 : ℝ) ∈ interior exModel.A := by
  show (2 : ℝ) ∈ interior (Ioi (1 : ℝ))
  rw [isOpen_Ioi.interior_eq]
  norm_num

lemma exModel_not_routeF : ¬ exModel.auxR1RouteF 2 := by
  intro h
  obtain ⟨L, hL⟩ := h 1 1 one_pos
  obtain ⟨b, hb3, hbL⟩ : ∃ b : ℝ, 3 ≤ b ∧ L + 1 ≤ b :=
    ⟨max 3 (L + 1), le_max_left _ _, le_max_right _ _⟩
  have hbA : b ∈ exModel.A := show (1 : ℝ) < b by linarith
  have hw : (1 : ℝ) ∈ Icc exModel.c 1 := show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩
  have key := hL 1 hw b hbA (by linarith)
  have hder : deriv (fun w => exModel.H w b) 1 = b := by
    show deriv (fun w => exH w b) 1 = b
    rw [(exH_hasDerivAt_w b 1).deriv]
    simp
  rw [hder, abs_of_pos (show (0 : ℝ) < b by linarith)] at key
  linarith

/-- **Result.** The H-only hypotheses of R1 hold in `exModel`, and `RouteF` fails at `a = 2`. -/
theorem routeF_not_implied_by_utility_hypotheses :
    exModel.AgentRiskAverse ∧ exModel.MarginalDisutilityPos ∧ IsPreconnected exModel.A ∧
      (2 : ℝ) ∈ interior exModel.A ∧ ¬ exModel.auxR1RouteF 2 :=
  ⟨exModel_agentRiskAverse, exModel_marginalDisutilityPos, exModel_isPreconnected,
    exModel_two_mem_interior, exModel_not_routeF⟩

end HolmstromProofs.H79R1RouteF
