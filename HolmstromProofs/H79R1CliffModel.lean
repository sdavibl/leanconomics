/-
`H79-R1` — a utility with a cliff **and** a finite limit: the utility side of the residual
`gap_highActionsAttractive`.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 12.

    H(w, b) = −exp(−w) − (exp(b(1 − w)) − 2) / b,   A = (1, ∞),   c = 0.

* `∂H/∂w = exp(−w) + exp(b(1 − w)) > 0` and `∂²H/∂w² = −exp(−w) − b·exp(b(1 − w)) < 0`;
* `∂H/∂b = ((1 + u)·exp(−u) − 2) / b² ≤ −1/b² < 0`, with `u = b(w − 1)`;
* as `b → ∞`: `H(w, b) → −exp(−w)` for `w > 1` and `→ −∞` for `w < 1`. The **cliff** is at
  `w = 1 > c`, and the limit is finite above it.

What is proved here, for **every** model `M` with this `A`, `H` and `c` (the other fields are
free):

* the H-only hypotheses of R1 (`AgentRiskAverse`, `MarginalDisutilityPos`, `A` preconnected);
* `¬RouteF` and `¬CliffAtOrBelowMinPay` at every action `a`;
* `∂H/∂w` is bounded on every band above the cliff (`lcRouteFOn` on `[lo, hi]` with `lo ≥ 1`);
* `H(w, b) > −exp(−w)` for `w ≥ 1`: every high action stays attractive at high pay. So the pay
  ceiling is **not** unattractive as soon as every ceiling `S` of `s` has `S ≥ 1` and
  `EU_s(a) ≤ −exp(−S)` (`clModel_not_payCeiling`).

What is **not** proved: that some `s` is second best in such a model with the signal informative
only below the cliff. That part depends on `ν`, `f` and `G`; see the note, section 12.
-/
import HolmstromProofs.H79R1HighAction

open MeasureTheory Set Filter

namespace HolmstromProofs.H79R1CliffModel

open Papers.Holmstrom1979

/-- The utility of the model: `H(w, b) = −exp(−w) − (exp(b(1 − w)) − 2) / b`. -/
noncomputable def clH (w b : ℝ) : ℝ := -Real.exp (-w) - (Real.exp (b * (1 - w)) - 2) / b

/-! ### Derivatives -/

lemma clH_hasDerivAt_w {b : ℝ} (hb : b ≠ 0) (w : ℝ) :
    HasDerivAt (fun w => clH w b) (Real.exp (-w) + Real.exp (b * (1 - w))) w := by
  have h1 := (hasDerivAt_neg' w).exp.neg
  have h2 := ((((hasDerivAt_id' w).const_sub 1).const_mul b).exp.sub_const 2).div_const b
  refine (h1.sub h2).congr_deriv ?_
  field_simp
  ring

lemma clH_deriv_w {b : ℝ} (hb : b ≠ 0) :
    deriv (fun w => clH w b) = fun w => Real.exp (-w) + Real.exp (b * (1 - w)) :=
  funext fun w => (clH_hasDerivAt_w hb w).deriv

lemma clH_hasDerivAt_ww (b w : ℝ) :
    HasDerivAt (fun w => Real.exp (-w) + Real.exp (b * (1 - w)))
      (-Real.exp (-w) - b * Real.exp (b * (1 - w))) w := by
  have h1 := (hasDerivAt_neg' w).exp
  have h2 := (((hasDerivAt_id' w).const_sub 1).const_mul b).exp
  refine (h1.add h2).congr_deriv ?_
  ring

lemma clH_hasDerivAt_b (w : ℝ) {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun b' => clH w b')
      (((1 + b * (w - 1)) * Real.exp (b * (1 - w)) - 2) / b ^ 2) b := by
  have h2 := (((hasDerivAt_id' b).mul_const (1 - w)).exp.sub_const 2).div (hasDerivAt_id' b) hb
  refine ((hasDerivAt_const b (-Real.exp (-w))).sub h2).congr_deriv ?_
  field_simp
  ring

/-- `(1 + u)·exp(−u) ≤ 1`, i.e. `1 + u ≤ exp u`. -/
lemma one_add_mul_exp_neg_le (u : ℝ) : (1 + u) * Real.exp (-u) ≤ 1 := by
  have h := Real.add_one_le_exp u
  have hpos := Real.exp_pos (-u)
  have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

lemma clH_deriv_b_neg {b : ℝ} (hb : 1 < b) (w : ℝ) :
    ((1 + b * (w - 1)) * Real.exp (b * (1 - w)) - 2) / b ^ 2 < 0 := by
  have h := one_add_mul_exp_neg_le (b * (w - 1))
  rw [show -(b * (w - 1)) = b * (1 - w) by ring] at h
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-! ### Properties, for every model with this `A`, `H` and `c` -/

variable {Y : Type*} [MeasurableSpace Y] {M : GeneralSignalModel Y}

section
variable (hA : M.A = Ioi 1) (hH : M.H = clH)
include hA hH

lemma clModel_agentRiskAverse : M.AgentRiskAverse := by
  intro b hb
  rw [hA] at hb
  have hb1 : (1 : ℝ) < b := hb
  have hb0 : b ≠ 0 := by positivity
  rw [hH]
  refine ⟨fun w => (clH_hasDerivAt_w hb0 w).differentiableAt, ?_, fun w => ?_⟩
  · rw [clH_deriv_w hb0]
    exact fun w => (clH_hasDerivAt_ww b w).differentiableAt
  · rw [clH_deriv_w hb0, (clH_hasDerivAt_ww b w).deriv]
    have := Real.exp_pos (-w)
    have := mul_pos (show (0 : ℝ) < b by linarith) (Real.exp_pos (b * (1 - w)))
    linarith

lemma clModel_marginalDisutilityPos : M.MarginalDisutilityPos := by
  intro w b hb
  rw [hA] at hb ⊢
  have hb1 : (1 : ℝ) < b := hb
  have hd := clH_hasDerivAt_b w (show b ≠ 0 by positivity)
  have hU : UniqueDiffWithinAt ℝ (Ioi (1 : ℝ)) b :=
    uniqueDiffWithinAt_of_mem_nhds (Ioi_mem_nhds hb1)
  rw [hH]
  refine ⟨hd.differentiableAt.differentiableWithinAt, ?_⟩
  rw [hd.hasDerivWithinAt.derivWithin hU]
  exact clH_deriv_b_neg hb1 w

omit hH in
lemma clModel_isPreconnected : IsPreconnected M.A := by
  rw [hA]; exact isPreconnected_Ioi

/-- `RouteF` fails at every action: `∂H/∂w (0, b) = 1 + exp b` is unbounded. -/
lemma clModel_not_routeF (hc : M.c = 0) (a : ℝ) : ¬ M.auxR1RouteF a := by
  intro h
  obtain ⟨L, hL⟩ := h 1 1 one_pos
  set b : ℝ := max (max (a + 1) 2) L with hbdef
  have hb2 : 2 ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hbA : b ∈ M.A := by rw [hA]; show (1 : ℝ) < b; linarith
  have hw : (0 : ℝ) ∈ Icc M.c 1 := by rw [hc]; exact ⟨le_rfl, zero_le_one⟩
  have key := hL 0 hw b hbA ((le_max_left _ _).trans (le_max_left _ _))
  rw [hH, (clH_hasDerivAt_w (show b ≠ 0 by positivity) 0).deriv] at key
  have he := Real.add_one_le_exp b
  have hLb : L ≤ b := le_max_right _ _
  simp only [neg_zero, Real.exp_zero, sub_zero, mul_one] at key
  rw [abs_of_pos (by positivity)] at key
  linarith

/-- The cliff is above `c`: at `w = 1/2` the utility is unbounded below along the actions. -/
lemma clModel_not_cliffAtOrBelowMinPay (hc : M.c = 0) (a : ℝ) :
    ¬ HolmstromProofs.H79R1.CliffAtOrBelowMinPay M a := by
  intro h
  obtain ⟨B, hB⟩ := h (1 / 2) (by rw [hc]; norm_num)
  set b : ℝ := max (max a 2) (16 * (|B| + 2)) with hbdef
  have hb2 : 2 ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hbB : 16 * (|B| + 2) ≤ b := le_max_right _ _
  have hbA : b ∈ M.A := by rw [hA]; show (1 : ℝ) < b; linarith
  have key := hB b hbA ((le_max_left _ _).trans (le_max_left _ _))
  rw [hH] at key
  unfold clH at key
  -- `exp(b/2) = exp(b/4)^2 ≥ (1 + b/4)^2 ≥ b^2/16`
  have h4 := Real.add_one_le_exp (b / 4)
  have hsq : Real.exp (b * (1 - 1 / 2)) = Real.exp (b / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hge : b ^ 2 / 16 ≤ Real.exp (b * (1 - 1 / 2)) := by
    rw [hsq]; nlinarith
  have hbpos : 0 < b := by linarith
  have hdiv : b / 16 - 2 / b ≤ (Real.exp (b * (1 - 1 / 2)) - 2) / b := by
    rw [le_div_iff₀ hbpos]
    have : (b / 16 - 2 / b) * b = b ^ 2 / 16 - 2 := by field_simp
    linarith
  have h2b : 2 / b ≤ 1 := by rw [div_le_one hbpos]; linarith
  have := Real.exp_pos (-(1 / 2 : ℝ))
  have hBa := neg_abs_le B
  linarith

/-- Above the cliff the marginal utility is bounded uniformly in the action: on `[lo, hi]` with
`lo ≥ 1`, `∂H/∂w ≤ exp(−w) + 1 ≤ 2`. -/
lemma clModel_routeFOn (a : ℝ) {lo hi : ℝ} (hlo : 1 ≤ lo) : M.lcRouteFOn a lo hi := by
  intro ρ _
  refine ⟨2, fun w hw b hb _ => ?_⟩
  rw [hA] at hb
  have hb1 : (1 : ℝ) < b := hb
  rw [hH, (clH_hasDerivAt_w (show b ≠ 0 by positivity) w).deriv]
  have h1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hw.1])
  have h2 : Real.exp (b * (1 - w)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hw.1]))
  rw [abs_of_pos (by positivity)]
  linarith

/-- Every high action stays attractive at high pay: `H(w, b) > −exp(−w)` for `w ≥ 1`. -/
lemma clModel_H_gt {w : ℝ} (hw : 1 ≤ w) {b : ℝ} (hb : b ∈ M.A) : -Real.exp (-w) < M.H w b := by
  rw [hA] at hb
  have hb1 : (1 : ℝ) < b := hb
  rw [hH]
  unfold clH
  have h2 : Real.exp (b * (1 - w)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have : (Real.exp (b * (1 - w)) - 2) / b < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-- The pay ceiling is not unattractive when every ceiling `S` of `s` is above the cliff and the
agent's utility at `a` is at most `−exp(−S)`. -/
lemma clModel_not_payCeiling (hc : M.c = 0) {s : ℝ → ℝ} {a : ℝ}
    (hS : ∀ S : ℝ, (∀ᵐ p ∂M.ν, s p.1 ≤ S) →
      1 ≤ S ∧ M.agentEU (payoffOnly s) a ≤ -Real.exp (-S)) :
    ¬ M.PayCeilingUnattractive s a := by
  rintro ⟨S, hSs, B, hBA, _, hlt⟩
  obtain ⟨h1, hEU⟩ := hS S hSs
  have hmem : S ∈ Icc M.c S := by rw [hc]; exact ⟨by linarith, le_rfl⟩
  have := hlt S hmem
  have := clModel_H_gt hA hH h1 hBA
  linarith

end

end HolmstromProofs.H79R1CliffModel
