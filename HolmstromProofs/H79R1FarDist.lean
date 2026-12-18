/-
`H79-R1` — the far actions are excluded when their outcome distribution is unattractive at a fixed
action `B`.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 26.

The first-order bounds of the tree (`lci_far_excluded`, `lcs_far_excluded`) control the gain of a
far action `b` under the perturbation through `∂H/∂w (s, b)`, which may blow up as `b → ∞`. With
`MarginalDisutilityPos`, `H(w, b) ≤ H(w, B)` for every wage `w` and every `b ≥ B`, so the agent's
utility at `b` under any contract is at most the utility of the outcome distribution `f_b` under
the fixed utility `H(·, B)`. If `∫ H(s, B)·f_b ≤ EU_s(a) − κ` for every `b ≥ B`
(`FarDistributionUnattractive`), the perturbation moves that bound by at most `O(|t|)` uniformly in
`b` (one Lipschitz constant of `H(·, B)` on the pay band of the good set), and the actions between
`a + ρ` and `B` form a compact set where `∂H/∂w` is bounded. Far actions are then excluded along
every bounded direction, and the reference's trichotomy closes R1 (`lcd_dominates`).

`PayCeilingUnattractive` (`H79R1HighAction.lean`) is the pointwise version of this condition:
`H(w, B) < EU_s(a)` at every pay `w` up to a ceiling of `s`. Here the condition is on the mean over
`f_b`, and `s` need not be bounded.

Declarations with the `lcd` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
-/
import HolmstromProofs.H79R1Temptation

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- **The far outcome distributions are unattractive at a fixed action** (flagged: a new case
hypothesis, ours, since 18/12). Some action `B ≥ a` and some `κ > 0` have, at every action
`b ≥ B`, `∫ H(s(x), B)·f(x, y, b) dν ≤ EU_s(a) − κ`: the outcome distribution of `b`, valued with
the utility of the action `B`, is worse than the agent's utility at `a`. -/
def FarDistributionUnattractive (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ B ∈ M.A, a ≤ B ∧ ∃ κ > 0, ∀ b ∈ M.A, B ≤ b →
    Integrable (fun p => M.H (s p.1) B * M.f p.1 p.2 b) M.ν ∧
    ∫ p, M.H (s p.1) B * M.f p.1 p.2 b ∂M.ν ≤ M.agentEU (payoffOnly s) a - κ

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- On the actions of `[a, B]`, the perturbation raises the agent's utility at every `(x, y)` by
at most `K·|t|·C·L`, where `L` bounds `|∂H/∂w|` on the pay band of the good set (concavity). -/
lemma lcd_pointwise_le {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {B L : ℝ} (hIcc : Icc a B ⊆ M.A) (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ Icc (-(|M.c| + |M.d| + ((n : ℝ) + 1) + 1)) (|M.c| + |M.d| + ((n : ℝ) + 1) + 1),
      ∀ b ∈ Icc a B, |deriv (fun w => M.H w b) w| ≤ L)
    {b : ℝ} (hb : b ∈ Icc a B) :
    ∀ᵐ p ∂M.ν, M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b ≤
      M.H (s p.1) b + ((n : ℝ) + 1) * (|t| * C) * L := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσ
  filter_upwards [H.pert_ae hC hn ht, hC] with p hp hCp
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hCp
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hφ := H.hconc b (hIcc hb)
    have htan := HolmstromProofs.H79R1.tangent_le hφ.1 hφ.2.1 hφ.2.2 (s p.1) (σ p.1 p.2 - s p.1)
    rw [add_sub_cancel] at htan
    have hτ : |σ p.1 p.2 - s p.1| ≤ K * (|t| * C) := by
      refine hp.2.2.1.trans ?_
      gcongr
    have hsI := good_s_mem hpg
    have hsm : s p.1 ∈ Icc (-(|M.c| + |M.d| + K + 1)) (|M.c| + |M.d| + K + 1) := by
      constructor
      · linarith [hsI.1, neg_abs_le M.c, abs_nonneg M.d]
      · linarith [hsI.2, le_abs_self M.d, abs_nonneg M.c]
    have hd := hL (s p.1) hsm b hb
    have h2 : (σ p.1 p.2 - s p.1) * deriv (fun w => M.H w b) (s p.1) ≤
        |σ p.1 p.2 - s p.1| * |deriv (fun w => M.H w b) (s p.1)| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : |σ p.1 p.2 - s p.1| * |deriv (fun w => M.H w b) (s p.1)| ≤ K * (|t| * C) * L :=
      mul_le_mul hτ hd (abs_nonneg _) (by positivity)
    linarith
  · have e : σ p.1 p.2 = s p.1 := hp.2.2.2.2.1 hpg
    rw [e]
    have : 0 ≤ K * (|t| * C) * L := by positivity
    linarith

/-- **Far actions are excluded when the far distributions are unattractive**, along any bounded
direction on a good set: below `a` the reference's `far_below`; on `[a + ρ, B]` the bounded
marginal utility; above `B` the monotonicity in the action and the fixed utility `H(·, B)`. -/
lemma lcd_far_excluded (hFD : M.FarDistributionUnattractive s a) {η : ℝ × Y → ℝ} {C : ℝ}
    {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) : lcFarExcl M s a η := by
  intro ρ hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨B, hBA, haB, κ, hκ, hFB⟩ := hFD
  have hIcc : Icc a B ⊆ M.A := H.hA.Icc_subset H.haA hBA
  obtain ⟨L, hL⟩ := M.aux_r1_deriv_bounded H.hconc H.hH2 isCompact_Icc hIcc
    (|M.c| + |M.d| + K + 1)
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  have hL'b : ∀ w ∈ Icc (-(|M.c| + |M.d| + K + 1)) (|M.c| + |M.d| + K + 1),
      ∀ b ∈ Icc a B, |deriv (fun w => M.H w b) w| ≤ L' :=
    fun w hw b hb => (hL w hw b hb).trans (le_max_left _ _)
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + K * C * L' + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  refine ⟨min (K⁻¹ ^ 2 / 2 / (C + 1)) (min (δ₀ / (2 * Q)) (κ / (2 * Q))), by positivity,
    fun t ht b hb hab => ?_⟩
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have ht2 : Q * |t| ≤ δ₀ / 2 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have ht3 : Q * |t| ≤ κ / 2 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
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
  have hKCL : 0 ≤ K * C * L' := by positivity
  have hQ2 : (K * C * L' + C) * |t| ≤ Q * |t| :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C']) hta
  rcases lt_or_ge b a with hba | hba
  · have := H.far_below hηm hC0 hC hn ht1 hb hba
    have h1 : C' * |t| ≤ |C'| * |t| := mul_le_mul_of_nonneg_right (le_abs_self _) hta
    have h2 : (|C'| + C) * |t| ≤ Q * |t| := mul_le_mul_of_nonneg_right (by linarith) hta
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσ
    have hσc := H.pert_inClass hηm hC hn ht1
    have hfb := (H.hdens b hb)
    rcases le_or_gt b B with hbB | hBb
    · -- `b ∈ [a + ρ, B]`: bounded marginal utility
      have hbI : b ∈ Icc a B := ⟨hba, hbB⟩
      have hpt := H.lcd_pointwise_le hC hn ht1 hIcc hL'0 hL'b hbI
      have hli : Integrable (fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b)
          M.ν := by
        have := (hσc.2 b hb).sub (H.hsb.1.1.2 b hb)
        refine this.congr (Eventually.of_forall fun p => ?_)
        simp only [Pi.sub_apply, payoffOnly]; ring
      have hΔ : M.agentEU σ b - M.agentEU (payoffOnly s) b ≤ K * (|t| * C) * L' := by
        rw [H.agentEU_sub hσc hb]
        calc ∫ p, (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b ∂M.ν
            ≤ ∫ p, K * (|t| * C) * L' * M.f p.1 p.2 b ∂M.ν := by
              refine integral_mono_ae hli (hfb.1.const_mul _) ?_
              filter_upwards [hpt, H.support hb] with p hp hfp
              exact mul_le_mul_of_nonneg_right (by linarith) hfp.le
          _ = K * (|t| * C) * L' := by rw [integral_const_mul, hfb.2, mul_one]
      have e : K * (|t| * C) * L' = K * C * L' * |t| := by ring
      linarith
    · -- `b > B`: monotonicity in the action and the fixed utility `H(·, B)`
      have hBI : B ∈ Icc a B := ⟨haB, le_rfl⟩
      have hpt := H.lcd_pointwise_le hC hn ht1 hIcc hL'0 hL'b hBI
      obtain ⟨hFi, hFle⟩ := hFB b hb hBb.le
      have hEU : M.agentEU σ b ≤
          ∫ p, M.H (s p.1) B * M.f p.1 p.2 b ∂M.ν + K * (|t| * C) * L' := by
        unfold agentEU
        calc ∫ p, M.H (σ p.1 p.2) b * M.f p.1 p.2 b ∂M.ν
            ≤ ∫ p, (M.H (s p.1) B * M.f p.1 p.2 b + K * (|t| * C) * L' * M.f p.1 p.2 b) ∂M.ν := by
              refine integral_mono_ae (hσc.2 b hb) (hFi.add (hfb.1.const_mul _)) ?_
              filter_upwards [hpt, H.support hb] with p hp hfp
              have hm : M.H (σ p.1 p.2) b ≤ M.H (σ p.1 p.2) B :=
                M.aux_r1_strictAntiOn H.hA H.hH2 (σ p.1 p.2) |>.antitoneOn hBA hb hBb.le
              have := mul_le_mul_of_nonneg_right (hm.trans hp) hfp.le
              linarith
          _ = ∫ p, M.H (s p.1) B * M.f p.1 p.2 b ∂M.ν + K * (|t| * C) * L' := by
              rw [integral_add hFi (hfb.1.const_mul _), integral_const_mul, hfb.2, mul_one]
      have e : K * (|t| * C) * L' = K * C * L' * |t| := by ring
      linarith

end AuxR1Setup

/-- **R1 from `RouteE`, `RouteI` and unattractive far distributions** (no bound on the payoff, no
`RouteF`, no bound on the temptation). -/
lemma lcd_dominates (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hFD : M.FarDistributionUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  rcases H.trichotomy with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
      ⟨⟨α, hα⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
  · exact H.lc_dominates_caseA hRE hRI (H.lcd_far_excluded hFD hm hC0 hC hn)
      hm hC0 hC hn h1 h2 h3
  · exact H.lc_dominates_caseC hRE hRI hα (H.lcd_far_excluded hFD hm hC0 hC hn)
      hm hC0 hC hn h1 h2

end GeneralSignalModel

end Papers.Holmstrom1979
