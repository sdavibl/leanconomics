/-
`H79-R1` — temptation bounded by the utility slack.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 22.

`IntegratedTemptationBounded` (`H79R1Temptation.lean`) asks that the integrated temptation
`∫ |∂H/∂w (s, b)|·f_b` of the high actions stay bounded over each pay band.
`TemptationSlackBounded` (a **case hypothesis, flagged**) only asks that it be at most `L` times the
utility slack `EU_s(a) − EU_s(b)` of the action: the temptation may explode, as long as the high
actions also become worse and worse under `s`. It is implied by `IntegratedTemptationBounded`,
because the slack is at least `δ(ρ) > 0` (`AgentChoiceWellSeparated`;
`temptationSlackBounded_of_integrated`).

With it, every bounded direction keeps the far actions out (`lct_far_excluded`): the gain
`K·|t|·C·∫ |∂H/∂w| f_b` of a high action is at most `K|t|CL·slack(b)`, at most half the slack for
small `t`. So the reference's trichotomy closes R1 (`lct_dominates`), exactly as in
`lci_dominates`. In the stable-profile language of `H79R1Stable.lean`, this is the hypothesis
"the slack grows at least like `T(b)`" of section 21.6, without any profile.
-/
import HolmstromProofs.H79R1Temptation

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- **Temptation bounded by the slack** (flagged: a case hypothesis, not in the paper). Over each
pay band `{s(x) ∈ [c + γ, m]}`, the integrated temptation `∫ |∂H/∂w (s, b)|·f_b` of the actions
`b ≥ a + ρ` is at most `L` times their utility slack `EU_s(a) − EU_s(b)`. -/
def TemptationSlackBounded (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ γ m ρ : ℝ, 0 < γ → 0 < ρ → ∃ L, ∀ b ∈ M.A, a + ρ ≤ b →
    Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
      (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b)) M.ν ∧
    ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
      (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) p ∂M.ν ≤
      L * (M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b)

/-- `IntegratedTemptationBounded` gives `TemptationSlackBounded`: the slack of an action
`b ≥ a + ρ` is at least `δ(ρ) > 0` (`AgentChoiceWellSeparated`). -/
lemma temptationSlackBounded_of_integrated {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ}
    (hsep : M.AgentChoiceWellSeparated s a) (hIT : M.IntegratedTemptationBounded s a) :
    M.TemptationSlackBounded s a := by
  intro γ m ρ hγ hρ
  obtain ⟨L, hL⟩ := hIT γ m ρ hγ hρ
  obtain ⟨δ, hδ, hsep'⟩ := hsep ρ hρ
  refine ⟨max L 0 / δ, fun b hb hab => ?_⟩
  obtain ⟨hi, hle⟩ := hL b hb hab
  refine ⟨hi, ?_⟩
  have hsl : δ ≤ M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b := by
    have := hsep' b hb (by rw [abs_of_nonneg (by linarith)]; linarith)
    linarith
  have hq : 0 ≤ max L 0 / δ := div_nonneg (le_max_right _ _) hδ.le
  calc _ ≤ max L 0 := hle.trans (le_max_left _ _)
    _ = max L 0 / δ * δ := by field_simp
    _ ≤ max L 0 / δ * (M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b) :=
        mul_le_mul_of_nonneg_left hsl hq

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- **Far actions are excluded when the temptation is bounded by the slack**, for every bounded
direction living on a good set. Structure of `lci_far_excluded`; above `a` the gain
`K·|t|·C·∫ |∂H/∂w| f_b ≤ K|t|CL·slack(b)` is at most half the slack, below `a` the reference's
`far_below`. -/
lemma lct_far_excluded (hTS : M.TemptationSlackBounded s a) {η : ℝ × Y → ℝ} {C : ℝ}
    {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) : lcFarExcl M s a η := by
  intro ρ hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨L, hL⟩ := hTS K⁻¹ (M.d + K) ρ (by positivity) hρ
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  set P : ℝ := 2 * (K * C * L') + 1 with hP
  have hPpos : 0 < P := by positivity
  refine ⟨min (min (K⁻¹ ^ 2 / 2 / (C + 1)) (1 / P)) (δ₀ / (4 * Q)), by positivity,
    fun t ht b hb hab => ?_⟩
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by linarith)] at this
  have htP : |t| * P ≤ 1 := by
    have := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hPpos] at this
  have ht2 : Q * |t| ≤ δ₀ / 4 := by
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
  have hCt : C * |t| ≤ Q * |t| := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C']) hta
  rcases lt_or_ge b a with hba | hba
  · have := H.far_below hηm hC0 hC hn ht1 hb hba
    have h1 : C' * |t| ≤ |C'| * |t| := mul_le_mul_of_nonneg_right (le_abs_self _) hta
    have h2 : (|C'| + C) * |t| ≤ Q * |t| := mul_le_mul_of_nonneg_right (by linarith) hta
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · have hab' : a + ρ ≤ b := by
      rw [abs_of_nonneg (by linarith)] at hab; linarith
    obtain ⟨hgi, hgL⟩ := hL b hb hab'
    have hΔ := H.lci_delta_le hηm hC hn ht1 hb hgi
    set S : ℝ := M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b with hS
    have hS0 : δ₀ ≤ S := by rw [hS]; linarith
    have hgL' : ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)}.indicator
        (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) p ∂M.ν ≤ L' * S :=
      hgL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have h3 : K * (|t| * C) * ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)}.indicator
        (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) p ∂M.ν ≤
        K * (|t| * C) * (L' * S) :=
      mul_le_mul_of_nonneg_left hgL' (by positivity)
    have h5 : |t| * (K * C * L') ≤ 1 / 2 := by
      have e : |t| * P = 2 * (|t| * (K * C * L')) + |t| := by rw [hP]; ring
      nlinarith
    have h4 : K * (|t| * C) * (L' * S) ≤ S / 2 := by
      have e : K * (|t| * C) * (L' * S) = (|t| * (K * C * L')) * S := by ring
      rw [e]
      have hS0' : 0 ≤ S := by linarith
      nlinarith
    linarith

end AuxR1Setup

/-- **R1 when the temptation is bounded by the slack**: `RouteE`, `RouteI` and
`TemptationSlackBounded` (no bound on the payoff, no `RouteF`). Generalizes `lci_dominates`. -/
lemma lct_dominates (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hTS : M.TemptationSlackBounded s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  rcases H.trichotomy with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
      ⟨⟨α, hα⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
  · exact H.lc_dominates_caseA hRE hRI (H.lct_far_excluded hTS hm hC0 hC hn)
      hm hC0 hC hn h1 h2 h3
  · exact H.lc_dominates_caseC hRE hRI hα (H.lct_far_excluded hTS hm hC0 hC hn)
      hm hC0 hC hn h1 h2

end GeneralSignalModel

end Papers.Holmstrom1979
