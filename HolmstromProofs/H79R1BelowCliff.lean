/-
`H79-R1` — far actions excluded by **mass below the cliff**.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 13.

`HighAction.lean` excluded the actions `b ≥ B` when every pay up to the ceiling `S` of `s` is
worse, at `B`, than `EU_s(a)`. Here a high action may be very attractive at high pay, as long as
it is punished enough on the states paid near or below the cliff. For each `b ≥ B` let

* `Z` be a set of states where `s ≤ w₀`, with `f(·, b)`-mass at least `P`;
* `m` bound `H(·, b)` on `[c, w₀ + ε]` (the pays of `Z`, after a perturbation of size `ε`);
* `T ≥ m` bound `H(·, b)` on `[c, S + ε]` (all pays).

Then `EU_σ(b) ≤ m·q + T·(1 − q) ≤ T + (m − T)·P` with `q = ∫_Z f(·, b) ≥ P`. If this stays
below `EU_s(a) − κ`, the actions `b ≥ B` are excluded for every contract close to `s`
(`BelowCliffMass`). The unattractive pay ceiling is the case `Z = ∅`
(`belowCliffMass_of_payCeiling`).

In the model of `H79R1CliffModel.lean`, a set of states paid at most `w₀ < 1` with mass bounded
below along the actions gives `m → −∞`, so the condition holds even though every high action
stays attractive at high pay (`clModel_belowCliffMass`).

Declarations with the `lcm` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
The proof of `lcm_far_excluded` repeats the structure of `lch_far_excluded'`
(`H79R1HighAction.lean`) with another bound on the actions `b ≥ B` (flagged duplication).
-/
import HolmstromProofs.H79R1CliffModel

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- From some action `B ≥ a` on, the agent's utility under any contract close to `s` stays at
least `κ` below `EU_s(a)`, because of the mass `P` that the action puts on states paid at most
`w₀`, where its utility is at most `m`. -/
def BelowCliffMass (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ S ε κ B : ℝ, 0 < ε ∧ 0 < κ ∧ (∀ᵐ p ∂M.ν, s p.1 ≤ S) ∧ B ∈ M.A ∧ a ≤ B ∧
    ∀ b ∈ M.A, B ≤ b → ∃ (Z : Set (ℝ × Y)) (w₀ m T P : ℝ), MeasurableSet Z ∧
      (∀ᵐ p ∂M.ν, p ∈ Z → s p.1 ≤ w₀) ∧ (∀ w ∈ Icc M.c (w₀ + ε), M.H w b ≤ m) ∧
      (∀ w ∈ Icc M.c (S + ε), M.H w b ≤ T) ∧ m ≤ T ∧ 0 ≤ P ∧
      P ≤ ∫ p in Z, M.f p.1 p.2 b ∂M.ν ∧ T + (m - T) * P ≤ M.agentEU (payoffOnly s) a - κ

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- An unattractive pay ceiling is the case `Z = ∅` of `BelowCliffMass`. -/
lemma belowCliffMass_of_payCeiling (hHU : M.PayCeilingUnattractive s a) :
    M.BelowCliffMass s a := by
  obtain ⟨S, hS, B, hBA, haB, hBlt⟩ := hHU
  set E0 := M.agentEU (payoffOnly s) a with hE0
  have hcB : Continuous fun w => M.H w B := (H.hconc B hBA).1.continuous
  obtain ⟨ε, hε, hεlt⟩ : ∃ ε > 0, ∀ w ∈ Icc M.c (S + ε), M.H w B < E0 := by
    by_cases hcS : M.c ≤ S
    · have hev : ∀ᶠ w in 𝓝 S, M.H w B < E0 :=
        hcB.continuousAt.eventually_lt continuousAt_const (hBlt S ⟨hcS, le_rfl⟩)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨r / 2, by positivity, fun w hw => ?_⟩
      by_cases hwS : w ≤ S
      · exact hBlt w ⟨hw.1, hwS⟩
      · refine hball ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hw.2]
    · refine ⟨(M.c - S) / 2, by linarith, fun w hw => ?_⟩
      exact absurd (hw.1.trans hw.2) (by linarith)
  obtain ⟨MB, hMBlt, hMB⟩ : ∃ MB, MB < E0 ∧ ∀ w ∈ Icc M.c (S + ε), M.H w B ≤ MB := by
    by_cases hne : (Icc M.c (S + ε)).Nonempty
    · obtain ⟨w₀, hw₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcB.continuousOn
      exact ⟨M.H w₀ B, hεlt w₀ hw₀, fun w hw => hmax hw⟩
    · exact ⟨E0 - 1, by linarith, fun w hw => absurd ⟨w, hw⟩ hne⟩
  have hanti := M.aux_r1_strictAntiOn H.hA H.hH2
  refine ⟨S, ε, E0 - MB, B, hε, by linarith, hS, hBA, haB, fun b hb hBb => ?_⟩
  have hbd : ∀ w ∈ Icc M.c (S + ε), M.H w b ≤ MB := fun w hw =>
    ((hanti w).antitoneOn hBA hb hBb).trans (hMB w hw)
  refine ⟨∅, S, MB, MB, 0, MeasurableSet.empty, Eventually.of_forall fun p hp => absurd hp
    (notMem_empty p), hbd, hbd, le_rfl, le_rfl, by simp, by linarith⟩

set_option maxHeartbeats 400000 in
/-- Far actions are excluded for every perturbation direction under `BelowCliffMass`. No bound on
the payoff and no `RouteF` are needed. -/
lemma lcm_far_excluded (hBC : M.BelowCliffMass s a) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) : lcFarExcl M s a η := by
  intro ρ hρ
  obtain ⟨S, ε, κ, B, hε, hκ, hS, hBA, haB, hBC⟩ := hBC
  set E0 := M.agentEU (payoffOnly s) a with hE0
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  -- derivative bound on the actions `b ∈ [a, B]`
  obtain ⟨T, hT⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((H.hconc a H.haA).1.continuous.continuousOn (s := Icc (M.c - 1) (M.d + K + 2)))
  obtain ⟨T', hT'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((H.hconc B hBA).1.continuous.continuousOn (s := Icc (M.c - 1) (M.d + K + 2)))
  have hanti := M.aux_r1_strictAntiOn H.hA H.hH2
  set L' : ℝ := max (T + T') 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (E0 - M.H M.c a) with hC'
  set Q : ℝ := |C'| + L' * K * C + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  refine ⟨min (min (min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q))) (κ / (2 * (C + 1))))
    (ε / (K * (C + 1))), by positivity, fun t ht' b hb hab => ?_⟩
  have ht := ht'.trans (min_le_left _ _)
  have htε : K * (|t| * (C + 1)) ≤ ε := by
    have h := ht'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have ht0 : |t| ≤ min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q)) := ht.trans (min_le_left _ _)
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht0.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have ht2 : Q * |t| ≤ δ₀ / 2 := by
    have := ht0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hta := abs_nonneg t
  have ht3 : C * |t| < κ := by
    have h := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hW := H.pert_agentEU_a hηm hC hn ht1
  have hℓ := H.phi_abs_le hC H.haA
  have hlow : E0 - C * |t| ≤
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
    have hLKC : 0 ≤ L' * K * C := by positivity
    have h2 : (|C'| + C) * |t| ≤ Q * |t| := mul_le_mul_of_nonneg_right (by linarith) hta
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · rcases le_or_gt B b with hBb | hbB
    · -- `b ≥ B`: mass below the cliff
      obtain ⟨Z, w₀, m, Tb, P, hZ, hZs, hm, hTb, hmT, hP0, hPZ, hbound⟩ := hBC b hb hBb
      have hcls := H.pert_inClass hηm hC hn ht1
      have hfI := (H.hdens b hb).1
      set q := ∫ p in Z, M.f p.1 p.2 b ∂M.ν with hq
      have hsum : q + ∫ p in Zᶜ, M.f p.1 p.2 b ∂M.ν = 1 := by
        rw [hq, integral_add_compl hZ hfI, (H.hdens b hb).2]
      have hle : M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b ≤ E0 - κ := by
        unfold agentEU
        have hint := hcls.2 b hb
        have hI1 : Integrable (Z.indicator fun p => m * M.f p.1 p.2 b) M.ν :=
          (hfI.const_mul m).indicator hZ
        have hI2 : Integrable (Zᶜ.indicator fun p => Tb * M.f p.1 p.2 b) M.ν :=
          (hfI.const_mul Tb).indicator hZ.compl
        calc ∫ p, M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b *
              M.f p.1 p.2 b ∂M.ν
            ≤ ∫ p, (Z.indicator (fun p => m * M.f p.1 p.2 b) p +
                Zᶜ.indicator (fun p => Tb * M.f p.1 p.2 b) p) ∂M.ν := by
              refine integral_mono_ae hint (hI1.add hI2) ?_
              filter_upwards [H.pert_ae hC hn ht1, hS, hC, H.support hb, hZs]
                with p hp hpS hCp hfp hpZ
              have hd := (abs_le.1 hp.2.2.1).2
              have hη : K * (|t| * |η p|) ≤ K * (|t| * (C + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hta) hKpos.le
              by_cases hpz : p ∈ Z
              · have hw : SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ∈
                    Icc M.c (w₀ + ε) := ⟨hp.2.1.1, by linarith [hpZ hpz]⟩
                have hpc : p ∉ Zᶜ := fun h => h hpz
                simp only [Set.indicator_of_mem hpz, Set.indicator_of_notMem hpc, add_zero]
                exact mul_le_mul_of_nonneg_right (hm _ hw) hfp.le
              · have hw : SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ∈
                    Icc M.c (S + ε) := ⟨hp.2.1.1, by linarith⟩
                have hpc : p ∈ Zᶜ := hpz
                simp only [Set.indicator_of_notMem hpz, Set.indicator_of_mem hpc, zero_add]
                exact mul_le_mul_of_nonneg_right (hTb _ hw) hfp.le
          _ = m * q + Tb * ∫ p in Zᶜ, M.f p.1 p.2 b ∂M.ν := by
              rw [integral_add hI1 hI2, integral_indicator hZ, integral_indicator hZ.compl,
                integral_const_mul, integral_const_mul]
          _ ≤ E0 - κ := by
              have hmul : (m - Tb) * (q - P) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              have hr : ∫ p in Zᶜ, M.f p.1 p.2 b ∂M.ν = 1 - q := by linarith
              rw [hr]
              have e : m * q + Tb * (1 - q) = Tb + (m - Tb) * P + (m - Tb) * (q - P) := by ring
              linarith
      linarith
    · -- `a ≤ b < B`: `H(·, b)` is squeezed between `H(·, B)` and `H(·, a)`
      have hLb : ∀ w ∈ Icc M.c (M.d + ((n : ℝ) + 1) + 1),
          |deriv (fun w => M.H w b) w| ≤ L' := by
        intro w hw
        have hup : ∀ v ∈ Icc (M.c - 1) (M.d + K + 2), M.H v b ≤ T := by
          intro v hv
          have h1 : M.H v b ≤ M.H v a := (hanti v).antitoneOn H.haA hb hba
          have h2 := hT v hv
          simp only [Real.norm_eq_abs] at h2
          linarith [le_abs_self (M.H v a)]
        have hlo : ∀ v ∈ Icc (M.c - 1) (M.d + K + 2), -T' ≤ M.H v b := by
          intro v hv
          have h1 : M.H v B ≤ M.H v b := (hanti v).antitoneOn hb hBA hbB.le
          have h2 := hT' v hv
          simp only [Real.norm_eq_abs] at h2
          linarith [neg_abs_le (M.H v B)]
        have hw0 : w ∈ Icc (M.c - 1) (M.d + K + 2) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hwp : w + 1 ∈ Icc (M.c - 1) (M.d + K + 2) :=
          ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hwm : w - 1 ∈ Icc (M.c - 1) (M.d + K + 2) :=
          ⟨by linarith [hw.1], by linarith [hw.2]⟩
        obtain ⟨d1, d2, d3⟩ := H.hconc b hb
        obtain ⟨hdl, hdu⟩ := HolmstromProofs.H79R1.deriv_bounds d1 d2 d3 w
        have a1 := hup w hw0
        have a2 := hup (w + 1) hwp
        have a3 := hlo w hw0
        have a4 := hlo (w - 1) hwm
        have a5 := hup (w - 1) hwm
        have a6 := hlo (w + 1) hwp
        rw [abs_le]
        constructor
        · have := le_max_left (T + T') 0
          linarith
        · have := le_max_left (T + T') 0
          linarith
      have := H.delta_abs_le hηm hC hn ht1 hb hL'0 hLb
      have h3 := (le_abs_self _).trans this
      have h4 : L' * (K * (|t| * C)) + C * |t| ≤ Q * |t| := by
        have e1 : L' * (K * (|t| * C)) = L' * K * C * |t| := by ring
        have e2 : Q * |t| = (|C'| + 1) * |t| + L' * K * C * |t| + C * |t| := by rw [hQ]; ring
        have e3 : 0 ≤ (|C'| + 1) * |t| := by positivity
        linarith
      linarith

end AuxR1Setup

/-- R1 from `RouteE`, `RouteI` and `BelowCliffMass` (no bound on the payoff, no `RouteF`). -/
lemma lcm_dominates (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hBC : M.BelowCliffMass s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  rcases H.trichotomy with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
      ⟨⟨α, hα⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
  · exact H.lc_dominates_caseA hRE hRI (H.lcm_far_excluded hBC hm hC0 hC hn)
      hm hC0 hC hn h1 h2 h3
  · exact H.lc_dominates_caseC hRE hRI hα (H.lcm_far_excluded hBC hm hC0 hC hn)
      hm hC0 hC hn h1 h2

end GeneralSignalModel

end Papers.Holmstrom1979

namespace HolmstromProofs.H79R1

open Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

/-- **Alternative proposal (adds a hypothesis, flagged):** R1 with a bounded payoff and
`BelowCliffMass`. `hBC` is **not** in the paper. It is weaker than an unattractive pay ceiling
(`belowCliffMass_of_payCeiling`). -/
theorem of_boundedPayoff_of_belowCliffMass (hdens : M.Density)
    (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f) {X : ℝ}
    (hX : ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hBC : M.BelowCliffMass s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  exact M.lcm_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1
    hH1d hsep hquad hquadlb hreg hzf hinf (H.routeE_of_bounded hX) (H.routeI_of_bounded hX) hBC

end HolmstromProofs.H79R1

namespace HolmstromProofs.H79R1CliffModel

open Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y] {M : GeneralSignalModel Y}

/-- In the cliff model, a set `Z` of states paid at most `w₀ < 1`, with `f(·, b)`-mass at least
`P > 0` from some action on, gives `BelowCliffMass`: there `H(w, b) ≤ (2 − exp(bγ))/b → −∞`
with `γ = (1 − w₀)/2`, while `H ≤ 2` everywhere. Every high action can still be attractive at
high pay (`clModel_H_gt`). -/
lemma clModel_belowCliffMass (hA : M.A = Ioi 1) (hH : M.H = clH) (hc : M.c = 0)
    {s : ℝ → ℝ} {a S w₀ P B₀ : ℝ} {Z : Set (ℝ × Y)}
    (hS : ∀ᵐ p ∂M.ν, s p.1 ≤ S) (hw₀ : w₀ < 1) (hZ : MeasurableSet Z)
    (hZs : ∀ᵐ p ∂M.ν, p ∈ Z → s p.1 ≤ w₀) (hP : 0 < P)
    (hmass : ∀ b ∈ M.A, B₀ ≤ b → P ≤ ∫ p in Z, M.f p.1 p.2 b ∂M.ν) :
    M.BelowCliffMass s a := by
  set γ : ℝ := (1 - w₀) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  set E0 := M.agentEU (payoffOnly s) a with hE0
  set Φ : ℝ := (|3 - E0| + 1) / P with hΦ
  have hΦ0 : 0 < Φ := by positivity
  have hΦP : Φ * P = |3 - E0| + 1 := by rw [hΦ]; field_simp
  set B : ℝ := max (max (max a 2) B₀) (4 * Φ / γ ^ 2) with hB
  have hB2 : 2 ≤ B := le_trans (le_max_right a 2) (le_trans (le_max_left _ _) (le_max_left _ _))
  have haB : a ≤ B := le_trans (le_max_left a 2) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBA : B ∈ M.A := by rw [hA]; show (1 : ℝ) < B; linarith
  refine ⟨S, γ, 1, B, hγ0, one_pos, hS, hBA, haB, fun b hb hBb => ?_⟩
  have hb1 : (1 : ℝ) < b := by rw [hA] at hb; exact hb
  have hbpos : 0 < b := by linarith
  have hb2 : 2 ≤ b := by linarith
  have hbB₀ : B₀ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hBb
  have hbΦ : 4 * Φ / γ ^ 2 ≤ b := le_trans (le_max_right _ _) hBb
  set E := Real.exp (b * γ) with hE
  have hEpos : 0 < E := Real.exp_pos _
  refine ⟨Z, w₀, (2 - E) / b, 2, P, hZ, hZs, ?_, ?_, ?_, hP.le, hmass b hb hbB₀, ?_⟩
  · -- on the pays of `Z`, `H(·, b) ≤ (2 − exp(bγ))/b`
    intro w hw
    rw [hc] at hw
    rw [hH]
    unfold clH
    have h1 : b * γ ≤ b * (1 - w) :=
      mul_le_mul_of_nonneg_left (by linarith [hw.2]) hbpos.le
    have h2 : E ≤ Real.exp (b * (1 - w)) := Real.exp_le_exp.2 h1
    have h3 := Real.exp_pos (-w)
    have h4 : (2 - E) / b = -((E - 2) / b) := by ring
    have h5 : (E - 2) / b ≤ (Real.exp (b * (1 - w)) - 2) / b :=
      (div_le_div_iff_of_pos_right hbpos).2 (by linarith)
    linarith
  · -- everywhere, `H(·, b) ≤ 2`
    intro w _
    rw [hH]
    unfold clH
    have h3 := Real.exp_pos (-w)
    have h6 : -2 ≤ (Real.exp (b * (1 - w)) - 2) / b := by
      rw [le_div_iff₀ hbpos]
      have := Real.exp_pos (b * (1 - w))
      nlinarith
    linarith
  · rw [div_le_iff₀ hbpos]
    nlinarith
  · -- `exp(bγ) ≥ (bγ/2)² ≥ bΦ`, so the bound is below `EU_s(a) − 1`
    have h7 : b * γ / 2 ≤ Real.exp (b * γ / 2) := by
      have := Real.add_one_le_exp (b * γ / 2)
      linarith
    have hbγ : 0 ≤ b * γ / 2 := by positivity
    have h8 : Real.exp (b * γ / 2) ^ 2 = E := by
      rw [hE, sq, ← Real.exp_add]
      ring_nf
    have h9 : (b * γ / 2) ^ 2 ≤ E := by
      rw [← h8]
      exact pow_le_pow_left₀ hbγ h7 2
    have h10 : 4 * Φ ≤ b * γ ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hbΦ
      linarith
    have h11 : b * Φ ≤ E := by nlinarith
    have hm : (2 - E) / b ≤ 1 - Φ := by
      rw [div_le_iff₀ hbpos]
      nlinarith
    have h12 : ((2 - E) / b - 2) * P ≤ (-Φ) * P :=
      mul_le_mul_of_nonneg_right (by linarith) hP.le
    have h13 : (-Φ) * P = -(|3 - E0| + 1) := by rw [neg_mul, hΦP]
    have h14 := le_abs_self (3 - E0)
    linarith

end HolmstromProofs.H79R1CliffModel
