/-
`H79-R1` — far actions excluded by a bound on the **integrated** marginal utility.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 15.

`RouteF` (and its variants `lcRouteFAbove`, `lcRouteFOn`) bounds `∂H/∂w (w, b)` **pointwise**,
for every pay `w` in a band and every high action `b`. The proof only needs the change of the
agent's expected utility under the perturbation, and by concavity of `H(·, b)` that change is at
most `t·K·C·E_b[|∂H/∂w (s, b)|]`, the marginal utility **at the contract `s`**, integrated against
the distribution of the high action `b`. `IntegratedTemptationBounded` bounds that integral.

In the cliff model (`H79R1CliffModel.lean`) the pointwise bound fails for pays below the cliff,
but the integral stays bounded if, along the high actions, the states paid just below the cliff
lose mass fast enough (faster than `exp(−b·(cliff − s))`), whatever happens at or above the cliff.

Declarations with the `lci` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
-/
import HolmstromProofs.H79R1Unbounded

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- The marginal utility at the contract `s`, `|∂H/∂w (s(x), b)|`, integrated against `f(·, b)` over
the states paid in `[c + γ, m]`, is integrable and bounded uniformly in the high actions
`b ≥ a + ρ`. -/
def IntegratedTemptationBounded (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ γ m ρ : ℝ, 0 < γ → 0 < ρ → ∃ L, ∀ b ∈ M.A, a + ρ ≤ b →
    Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
      (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b)) M.ν ∧
    ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
      (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) p ∂M.ν ≤ L

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- One-sided bound on the change of the agent's expected utility under the perturbation, by the
integrated marginal utility at `s` (concavity of `H(·, b)`). -/
lemma lci_delta_le {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {b : ℝ} (hb : b ∈ M.A)
    (hgi : Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹) (M.d + ((n : ℝ) + 1))}.indicator
      (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b)) M.ν) :
    M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
      M.agentEU (payoffOnly s) b ≤
    ((n : ℝ) + 1) * (|t| * C) *
      ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹) (M.d + ((n : ℝ) + 1))}.indicator
        (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) p ∂M.ν := by
  set K : ℝ := (n : ℝ) + 1 with hK
  set Z : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)} with hZ
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσ
  have hσc := H.pert_inClass hηm hC hn ht
  rw [H.agentEU_sub hσc hb, ← integral_const_mul]
  have hli : Integrable (fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b) M.ν := by
    have := (hσc.2 b hb).sub (H.hsb.1.1.2 b hb)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffOnly]; ring
  refine integral_mono_ae hli (hgi.const_mul _) ?_
  have hφ := H.hconc b hb
  filter_upwards [H.pert_ae hC hn ht, hC, H.support hb] with p hp hCp hfp
  have hK0 : 0 ≤ K := by positivity
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hsI := good_s_mem hpg
    have hcs : M.c + K⁻¹ ≤ s p.1 := hpg.1.2.1
    have hpZ : p ∈ Z := ⟨hcs, hsI.2⟩
    rw [Set.indicator_of_mem hpZ]
    have htan := HolmstromProofs.H79R1.tangent_le hφ.1 hφ.2.1 hφ.2.2 (s p.1) (σ p.1 p.2 - s p.1)
    rw [add_sub_cancel] at htan
    have hτ : |σ p.1 p.2 - s p.1| ≤ K * (|t| * C) := by
      refine hp.2.2.1.trans ?_
      gcongr
    have h1 : M.H (σ p.1 p.2) b - M.H (s p.1) b ≤
        K * (|t| * C) * |deriv (fun w => M.H w b) (s p.1)| := by
      have h2 : (σ p.1 p.2 - s p.1) * deriv (fun w => M.H w b) (s p.1) ≤
          |σ p.1 p.2 - s p.1| * |deriv (fun w => M.H w b) (s p.1)| := by
        rw [← abs_mul]; exact le_abs_self _
      have h3 : |σ p.1 p.2 - s p.1| * |deriv (fun w => M.H w b) (s p.1)| ≤
          K * (|t| * C) * |deriv (fun w => M.H w b) (s p.1)| :=
        mul_le_mul_of_nonneg_right hτ (abs_nonneg _)
      linarith
    calc (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b
        ≤ K * (|t| * C) * |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b :=
          mul_le_mul_of_nonneg_right h1 hfp.le
      _ = K * (|t| * C) * (|deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) := by ring
  · rw [hp.2.2.2.2.1 hpg, sub_self, zero_mul]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hCp
    have : 0 ≤ Z.indicator (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) p := by
      by_cases hpZ : p ∈ Z
      · rw [Set.indicator_of_mem hpZ]; exact mul_nonneg (abs_nonneg _) hfp.le
      · rw [Set.indicator_of_notMem hpZ]
    positivity

/-- Far actions are excluded under `IntegratedTemptationBounded` (no `RouteF`, no bound on the
payoff). Structure of `lc_far_excluded`; below `a` the reference's `far_below`. -/
lemma lci_far_excluded (hIT : M.IntegratedTemptationBounded s a) {η : ℝ × Y → ℝ} {C : ℝ}
    {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) : lcFarExcl M s a η := by
  intro ρ hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨L, hL⟩ := hIT K⁻¹ (M.d + K) ρ (by positivity) hρ
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + K * C * L' + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  refine ⟨min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q)), by positivity, fun t ht b hb hab => ?_⟩
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have ht2 : Q * |t| ≤ δ₀ / 2 := by
    have := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hta := abs_nonneg t
  have hW := H.pert_agentEU_a hηm hC hn ht1
  have hℓ := H.phi_abs_le hC H.haA
  have hlow : M.agentEU (payoffOnly s) a - C * |t| ≤
      M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a := by
    rw [hW]
    have : -(C * |t|) ≤ t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν := by
      have h1 := neg_abs_le (t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
      rw [abs_mul] at h1
      have h2 : |t| * |∫ p, η p * M.f p.1 p.2 a ∂M.ν| ≤ |t| * C :=
        mul_le_mul_of_nonneg_left hℓ hta
      linarith
    linarith
  have hsb := hsep b hb hab
  rcases lt_or_ge b a with hba | hba
  · have := H.far_below hηm hC0 hC hn ht1 hb hba
    have h1 : C' * |t| ≤ |C'| * |t| := mul_le_mul_of_nonneg_right (le_abs_self _) hta
    have hKCL : 0 ≤ K * C * L' := by positivity
    have h2 : (|C'| + C) * |t| ≤ Q * |t| := mul_le_mul_of_nonneg_right (by linarith) hta
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · have hab' : a + ρ ≤ b := by
      rw [abs_of_nonneg (by linarith)] at hab; linarith
    obtain ⟨hgi, hgL⟩ := hL b hb hab'
    have hΔ := H.lci_delta_le hηm hC hn ht1 hb hgi
    have h3 : K * (|t| * C) * ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)}.indicator
        (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) p ∂M.ν ≤
        K * (|t| * C) * L' := by
      have : 0 ≤ K * (|t| * C) := by positivity
      exact mul_le_mul_of_nonneg_left (hgL.trans (le_max_left _ _)) this
    have h4 : K * (|t| * C) * L' + C * |t| ≤ Q * |t| := by
      have : K * (|t| * C) * L' = K * C * L' * |t| := by ring
      rw [this]; nlinarith [abs_nonneg C']
    linarith

end AuxR1Setup

/-- R1 from `RouteE`, `RouteI` and `IntegratedTemptationBounded` (no bound on the payoff, no
`RouteF`). -/
lemma lci_dominates (M : GeneralSignalModel Y) (hdens : M.Density)
    (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hIT : M.IntegratedTemptationBounded s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  rcases H.trichotomy with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
      ⟨⟨α, hα⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
  · exact H.lc_dominates_caseA hRE hRI (H.lci_far_excluded hIT hm hC0 hC hn)
      hm hC0 hC hn h1 h2 h3
  · exact H.lc_dominates_caseC hRE hRI hα (H.lci_far_excluded hIT hm hC0 hC hn)
      hm hC0 hC hn h1 h2

end GeneralSignalModel

end Papers.Holmstrom1979
