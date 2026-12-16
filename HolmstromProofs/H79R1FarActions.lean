/-
`H79-R1` — analysis of the open case `gap_farActions` (bounded payoff, `RouteF` false).

Mathematical notes: `notas/H79R1-gap-farActions.md`.

Main facts proved here (none uses `sorry`):

* `tangent_le` — a twice-differentiable function with negative second derivative lies below
  its tangent lines.
* `H_shift_le` — **envelope lemma.** If `H` is concave in wealth and decreasing in the action,
  then for actions `b' ≤ b` and `|τ| ≤ ε`:
  `H(w + τ, b) ≤ H(w, b') + ε·|∂H/∂w (w, b')|`.
  So at far actions the gain from shifting wealth by `τ` is controlled by a *fixed* action `b'`.
* `routeF_of_farUtilityBoundedBelow` — **characterization.** `RouteF` holds as soon as `H` is
  bounded below at the far actions on bounded wealth intervals. Equivalently
  (`not_farUtilityBoundedBelow_of_not_routeF`): in the open case `gap_farActions`, the agent's
  utility **goes to `−∞`** at some wealth level, along the far actions.
* `of_boundedPayoff_of_farUtilityBoundedBelow` — R1 with a bounded payoff and far-action
  utility bounded below (**alternative proposal**: that hypothesis is not in the paper). It
  covers, e.g., an unbounded `A` with a separable `H(w, b) = U(w) − V(b)` and `V` bounded.
-/
import HolmstromProofs.H79R1

open MeasureTheory Set Filter Topology

namespace HolmstromProofs.H79R1

open Papers.Holmstrom1979

/-! ### Real analysis -/

/-- A function with `φ'' < 0` lies below its tangent line at every point. -/
lemma tangent_le {φ : ℝ → ℝ} (h1 : Differentiable ℝ φ) (h2 : Differentiable ℝ (deriv φ))
    (h3 : ∀ w, deriv (deriv φ) w < 0) (w τ : ℝ) : φ (w + τ) ≤ φ w + τ * deriv φ w := by
  have hanti : Antitone (deriv φ) := antitone_of_deriv_nonpos h2 (fun x => (h3 x).le)
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope φ (show w + τ < w by linarith)
      h1.continuous.continuousOn h1.differentiableOn
    have hne : w - (w + τ) ≠ 0 := by intro h; linarith
    have e := (eq_div_iff hne).1 hd
    have e' : φ (w + τ) = φ w + τ * deriv φ ξ := by linear_combination e
    have hle : τ * deriv φ ξ ≤ τ * deriv φ w :=
      mul_le_mul_of_nonpos_left (hanti hξ.2.le) hτ.le
    linarith
  · simp
  · obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope φ (show w < w + τ by linarith)
      h1.continuous.continuousOn h1.differentiableOn
    have hne : w + τ - w ≠ 0 := by intro h; linarith
    have e := (eq_div_iff hne).1 hd
    have e' : φ (w + τ) = φ w + τ * deriv φ ξ := by linear_combination -e
    have hle : τ * deriv φ ξ ≤ τ * deriv φ w :=
      mul_le_mul_of_nonneg_left (hanti hξ.1.le) hτ.le
    linarith

/-- Two-sided bound on the derivative of a function with `φ'' < 0` by unit differences. -/
lemma deriv_bounds {φ : ℝ → ℝ} (h1 : Differentiable ℝ φ) (h2 : Differentiable ℝ (deriv φ))
    (h3 : ∀ w, deriv (deriv φ) w < 0) (w : ℝ) :
    φ (w + 1) - φ w ≤ deriv φ w ∧ deriv φ w ≤ φ w - φ (w - 1) := by
  have hp := tangent_le h1 h2 h3 w 1
  have hm := tangent_le h1 h2 h3 w (-1)
  rw [← sub_eq_add_neg] at hm
  constructor <;> linarith

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

/-! ### The envelope lemma -/

/-- **Envelope lemma.** With `H` concave in wealth and decreasing in the action: for actions
`b' ≤ b` in `A` and `|τ| ≤ ε`, `H(w + τ, b) ≤ H(w, b') + ε·|∂H/∂w (w, b')|`. -/
lemma H_shift_le (hconc : M.AgentRiskAverse) (hH2 : M.MarginalDisutilityPos)
    (hA : IsPreconnected M.A) {w τ ε b b' : ℝ} (hb' : b' ∈ M.A) (hb : b ∈ M.A) (hbb : b' ≤ b)
    (hτ : |τ| ≤ ε) :
    M.H (w + τ) b ≤ M.H w b' + ε * |deriv (fun v => M.H v b') w| := by
  have h1 : M.H (w + τ) b ≤ M.H (w + τ) b' :=
    (M.aux_r1_strictAntiOn hA hH2 (w + τ)).antitoneOn hb' hb hbb
  obtain ⟨d1, d2, d3⟩ := hconc b' hb'
  have h2 : M.H (w + τ) b' ≤ M.H w b' + τ * deriv (fun v => M.H v b') w :=
    tangent_le d1 d2 d3 w τ
  have h3 : τ * deriv (fun v => M.H v b') w ≤ ε * |deriv (fun v => M.H v b') w| :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hτ (abs_nonneg _))
  linarith

/-! ### `RouteF` fails only where the far-action utility goes to `−∞` -/

/-- At the actions `b ≥ a + ρ`, the agent's utility is bounded below on every bounded wealth
interval `[c − 1, m + 1]`. -/
def FarUtilityBoundedBelow (a : ℝ) : Prop :=
  ∀ m ρ : ℝ, 0 < ρ → ∃ B : ℝ, ∀ w ∈ Icc (M.c - 1) (m + 1), ∀ b ∈ M.A, a + ρ ≤ b → B ≤ M.H w b

/-- **Characterization.** `FarUtilityBoundedBelow` implies `RouteF`. The upper bound comes for
free from monotonicity in the action (`H(w, b) ≤ H(w, a)`), and the derivative is squeezed
between unit differences (`deriv_bounds`). -/
lemma routeF_of_farUtilityBoundedBelow (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hA : IsPreconnected M.A) {a : ℝ} (ha : a ∈ M.A)
    (hlb : FarUtilityBoundedBelow M a) : M.auxR1RouteF a := by
  intro m ρ hρ
  obtain ⟨B, hB⟩ := hlb m ρ hρ
  obtain ⟨T, hT⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hconc a ha).1.continuous.continuousOn (s := Icc (M.c - 1) (m + 1)))
  have hanti := M.aux_r1_strictAntiOn hA hH2
  refine ⟨T - B, fun w hw b hb hab => ?_⟩
  have hab' : a ≤ b := by linarith
  have hup : ∀ v ∈ Icc (M.c - 1) (m + 1), M.H v b ≤ T := by
    intro v hv
    have h1 : M.H v b ≤ M.H v a := (hanti v).antitoneOn ha hb hab'
    have h2 := hT v hv
    simp only [Real.norm_eq_abs] at h2
    linarith [le_abs_self (M.H v a)]
  have hw0 : w ∈ Icc (M.c - 1) (m + 1) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hwp : w + 1 ∈ Icc (M.c - 1) (m + 1) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hwm : w - 1 ∈ Icc (M.c - 1) (m + 1) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨d1, d2, d3⟩ := hconc b hb
  obtain ⟨hlo, hhi⟩ := deriv_bounds d1 d2 d3 w
  have a1 := hup w hw0
  have a2 := hup (w + 1) hwp
  have a3 := hup (w - 1) hwm
  have b1 := hB w hw0 b hb hab
  have b2 := hB (w + 1) hwp b hb hab
  have b3 := hB (w - 1) hwm b hb hab
  rw [abs_le]
  constructor <;> linarith

/-- Contrapositive: in the open case `gap_farActions` (`¬ RouteF`), the far-action utility is
**not** bounded below on some bounded wealth interval. -/
lemma not_farUtilityBoundedBelow_of_not_routeF (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hA : IsPreconnected M.A) {a : ℝ} (ha : a ∈ M.A)
    (hRF : ¬ M.auxR1RouteF a) : ¬ FarUtilityBoundedBelow M a :=
  fun hlb => hRF (routeF_of_farUtilityBoundedBelow M hconc hH2 hA ha hlb)

/-- **Alternative proposal (adds hypotheses, flagged):** R1 with a bounded payoff and
far-action utility bounded below. `hX` and `hlb` are **not** in the paper. -/
theorem of_boundedPayoff_of_farUtilityBoundedBelow (hdens : M.Density)
    (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hlb : FarUtilityBoundedBelow M a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  of_boundedPayoff_of_routeF M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc
    hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hX
    (routeF_of_farUtilityBoundedBelow M hconc hH2 hA (interior_subset hinterior) hlb)

end HolmstromProofs.H79R1
