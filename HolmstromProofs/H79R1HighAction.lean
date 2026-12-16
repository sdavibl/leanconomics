/-
`H79-R1` — far actions excluded by an **unattractive high action**.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 10.

With a bounded payoff (`|x| ≤ X`), every contract of the class pays in `[c, d + X]`. Suppose some
action `B ≥ a` of `A` is so costly that even the best pay in `[c, d + X]` gives the agent less
than his current expected utility `EU_s(a)` (`HighActionUnattractive`). Then:

* every action `b ≥ B` is worse than `a` for **every** contract close to `s` (`H(·, b) ≤ H(·, B)`);
* on the actions `b ∈ [a, B]`, `H(·, b)` is squeezed between `H(·, B)` and `H(·, a)`, so
  `∂H/∂w` is bounded on bounded wealth intervals (unit differences, `deriv_bounds`).

So the far actions are excluded (`lch_far_excluded`) with **no** condition on where the signal
is informative and no `RouteF`. In the example `H(w, b) = −exp(b(1−w)) − b`, `H(w, B) ≤ −B`, so the
condition holds as soon as `B > −EU_s(a)` (`exH_highActionUnattractive`).

Declarations with the `lch` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
-/
import HolmstromProofs.H79R1Band

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- Some action `B ≥ a` gives the agent less than `EU_s(a)` at every pay in `[c, d + X]`. -/
def HighActionUnattractive (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a X : ℝ) : Prop :=
  ∃ B ∈ M.A, a ≤ B ∧ ∀ w ∈ Icc M.c (M.d + X), M.H w B < M.agentEU (payoffOnly s) a

/-- Weaker form: `s ≤ S` a.e. and some action `B ≥ a` gives less than `EU_s(a)` at every pay in
`[c, S]` (only the pays of `s` itself matter, not the whole range of the class). -/
def PayCeilingUnattractive (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ S : ℝ, (∀ᵐ p ∂M.ν, s p.1 ≤ S) ∧
    ∃ B ∈ M.A, a ≤ B ∧ ∀ w ∈ Icc M.c S, M.H w B < M.agentEU (payoffOnly s) a

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- With a bounded payoff, an unattractive high action gives an unattractive pay ceiling. -/
lemma payCeiling_of_highAction {X : ℝ} (hX : ∀ᵐ p ∂M.ν, |p.1| ≤ X)
    (hHU : M.HighActionUnattractive s a X) : M.PayCeilingUnattractive s a := by
  obtain ⟨B, hBA, haB, hB⟩ := hHU
  refine ⟨M.d + X, ?_, B, hBA, haB, hB⟩
  filter_upwards [hX, H.hsb.1.1.1] with p hpX hsp
  have h2 : s p.1 ≤ M.d + p.1 := hsp.2
  linarith [(abs_le.1 hpX).2]

/-- Far actions are excluded for every perturbation direction when some high action is
unattractive at every pay up to the ceiling of `s`. No bound on the payoff is needed. -/
lemma lch_far_excluded' (hHU : M.PayCeilingUnattractive s a) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) : lcFarExcl M s a η := by
  intro ρ hρ
  obtain ⟨S, hS, B, hBA, haB, hBlt⟩ := hHU
  set E0 := M.agentEU (payoffOnly s) a with hE0
  have hcB : Continuous fun w => M.H w B := (H.hconc B hBA).1.continuous
  -- a margin above the ceiling where `B` is still unattractive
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
  -- the best pay at `B` is still worse than `E0`
  obtain ⟨MB, hMBlt, hMB⟩ : ∃ MB, MB < E0 ∧ ∀ w ∈ Icc M.c (S + ε), M.H w B ≤ MB := by
    by_cases hne : (Icc M.c (S + ε)).Nonempty
    · obtain ⟨w₀, hw₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcB.continuousOn
      exact ⟨M.H w₀ B, hεlt w₀ hw₀, fun w hw => hmax hw⟩
    · exact ⟨E0 - 1, by linarith, fun w hw => absurd ⟨w, hw⟩ hne⟩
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
  have hgap : 0 < E0 - MB := by linarith
  refine ⟨min (min (min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q))) ((E0 - MB) / (2 * (C + 1))))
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
  have ht3 : C * |t| < E0 - MB := by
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
    · -- `b ≥ B`: the perturbed contract pays in `[c, S + ε]`, where `H(·, b) ≤ H(·, B) ≤ MB`
      have hcls := H.pert_inClass hηm hC hn ht1
      have hle : M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b ≤ MB := by
        unfold agentEU
        have hint := hcls.2 b hb
        have hfI := (H.hdens b hb).1
        calc ∫ p, M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b *
              M.f p.1 p.2 b ∂M.ν ≤ ∫ p, MB * M.f p.1 p.2 b ∂M.ν := by
              refine integral_mono_ae hint (hfI.const_mul MB) ?_
              filter_upwards [H.pert_ae hC hn ht1, hS, hC, H.support hb] with p hp hpS hCp hfp
              refine mul_le_mul_of_nonneg_right ?_ hfp.le
              have hd := (abs_le.1 hp.2.2.1).2
              have hη : K * (|t| * |η p|) ≤ K * (|t| * (C + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hta) hKpos.le
              have hw : SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ∈
                  Icc M.c (S + ε) := ⟨hp.2.1.1, by linarith⟩
              exact ((hanti _).antitoneOn hBA hb hBb).trans (hMB _ hw)
          _ = MB := by rw [integral_const_mul, (H.hdens b hb).2, mul_one]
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

/-- Far actions are excluded when the payoff is bounded and some high action is unattractive at
every pay of the class. -/
lemma lch_far_excluded {X : ℝ} (hX : ∀ᵐ p ∂M.ν, |p.1| ≤ X)
    (hHU : M.HighActionUnattractive s a X) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) : lcFarExcl M s a η :=
  H.lch_far_excluded' (H.payCeiling_of_highAction hX hHU) hηm hC0 hC hn

end AuxR1Setup

/-- R1 from `RouteE`, `RouteI` and an unattractive pay ceiling (no bound on the payoff). -/
lemma lch_dominates (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hHU : M.PayCeilingUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  rcases H.trichotomy with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
      ⟨⟨α, hα⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
  · exact H.lc_dominates_caseA hRE hRI (H.lch_far_excluded' hHU hm hC0 hC hn)
      hm hC0 hC hn h1 h2 h3
  · exact H.lc_dominates_caseC hRE hRI hα (H.lch_far_excluded' hHU hm hC0 hC hn)
      hm hC0 hC hn h1 h2

end GeneralSignalModel

end Papers.Holmstrom1979

namespace HolmstromProofs.H79R1

open Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

/-- **Alternative proposal (adds a hypothesis, flagged):** R1 with a bounded payoff `|x| ≤ X`,
`s ≤ S` a.e. and an action `B ≥ a` that gives the agent less than `EU_s(a)` at every pay in
`[c, S]`. `hHU` is **not** in the paper. No `RouteF` and no condition on where the signal is
informative. -/
theorem of_boundedPayoff_of_payCeiling (hdens : M.Density)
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
    (hX : ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hHU : M.PayCeilingUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  exact M.lch_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1
    hH1d hsep hquad hquadlb hreg hzf hinf (H.routeE_of_bounded hX) (H.routeI_of_bounded hX) hHU

/-- **Alternative proposal (adds a hypothesis, flagged):** R1 with a bounded payoff `|x| ≤ X`
and an action `B ≥ a` that gives the agent less than `EU_s(a)` at every pay in `[c, d + X]`.
`hHU` is **not** in the paper. No `RouteF` and no condition on where the signal is
informative. -/
theorem of_boundedPayoff_of_highActionUnattractive (hdens : M.Density)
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
    (hX : ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hHU : M.HighActionUnattractive s a X) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  exact of_boundedPayoff_of_payCeiling M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
    hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hX (H.payCeiling_of_highAction hX hHU)

/-- In the example `H(w, b) = −exp(b(1−w)) − b` of `H79R1RouteF.lean` (`A = (1, ∞)`), for any
target level `E0` and any `X`, some action `B ≥ a` gives less than `E0` at every pay:
`H(w, B) ≤ −B`. -/
lemma exH_highActionUnattractive (a E0 X : ℝ) :
    ∃ B ∈ H79R1RouteF.exModel.A, a ≤ B ∧
      ∀ w ∈ Icc H79R1RouteF.exModel.c (H79R1RouteF.exModel.d + X),
        H79R1RouteF.exModel.H w B < E0 := by
  refine ⟨max (max a 2) (1 - E0), ?_, ?_, fun w _ => ?_⟩
  · show (1 : ℝ) < max (max a 2) (1 - E0)
    have := le_max_left (max a 2) (1 - E0)
    have := le_max_right a 2
    linarith
  · exact (le_max_left a 2).trans (le_max_left _ _)
  · show -Real.exp (max (max a 2) (1 - E0) * (1 - w)) - max (max a 2) (1 - E0) < E0
    have := Real.exp_pos (max (max a 2) (1 - E0) * (1 - w))
    have := le_max_right (max a 2) (1 - E0)
    linarith

end HolmstromProofs.H79R1
