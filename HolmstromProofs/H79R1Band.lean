/-
`H79-R1` — the case "cliff above `c`": perturbations supported on a **safe band** of pay.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 9.

The reference perturbs the second-best rule `s` by `t·η` in utility at `a`. The gain that the
perturbation gives the agent at a far action `b` only involves `∂H/∂w (·, b)` at the pay levels
of the states where `η ≠ 0`. If `η` is supported on a measurable set `S` of states whose pay
lies in a band `[u, v]`, it is enough to bound `∂H/∂w` on `[u − δ, v + δ]`
(`lcRouteFOn`). In the example `H(w, b) = −exp(b(1−w)) − b` of `H79R1RouteF.lean`,
`∂H/∂w = b·exp(b(1−w))` is bounded on every band above `w = 1`, although `RouteF` fails.

* `lcb_pert_diff_bound`, `lcb_delta_abs_le`, `lcb_far_excluded` — far actions are excluded for
  every `η` supported on such an `S`.
* `lcb_trichotomy` — the reference's `trichotomy` run on the measure `ν` restricted to `S`: if
  (16) fails on `S`, there is an improving direction supported on `S`.
* `lc_dominates_of_safeBand` — R1 when such a band exists (`SafeInformativeBand`).
* `HolmstromProofs.H79R1.of_boundedPayoff_of_safeBand` — the same with a bounded payoff.

Declarations with the `lcb` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
-/
import HolmstromProofs.H79R1Cliff
import HolmstromProofs.H79R1RouteF

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- `RouteF` on the wealth band `[lo, hi]`: `∂H/∂w` is bounded there, uniformly in the actions
`b ≥ a + ρ`. -/
def lcRouteFOn (M : GeneralSignalModel Y) (a lo hi : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ L, ∀ w ∈ Icc lo hi, ∀ b ∈ M.A, a + ρ ≤ b →
    |deriv (fun w => M.H w b) w| ≤ L

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- Utility gain of the perturbation at an action `b`, state by state, when `η ≠ 0` only at
states with pay in `[u, v]` and the perturbation moves pay by at most `δ`. -/
lemma lcb_pert_diff_bound {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {u v δ : ℝ}
    (htδ : ((n : ℝ) + 1) * (|t| * C) ≤ δ) (hS : ∀ᵐ p ∂M.ν, η p ≠ 0 → s p.1 ∈ Icc u v)
    {b : ℝ} (hb : b ∈ M.A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ Icc (u - δ) (v + δ), |deriv (fun w => M.H w b) w| ≤ L) :
    ∀ᵐ p ∂M.ν, |M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b -
      M.H (s p.1) b| ≤ L * (((n : ℝ) + 1) * (|t| * C)) := by
  filter_upwards [H.pert_ae hC hn ht, hC, hS] with p hp hCp hSp
  have hC0' : 0 ≤ C := (abs_nonneg _).trans hCp
  by_cases hη : η p = 0
  · have h : |SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 - s p.1| ≤ 0 := by
      have := hp.2.2.1
      rwa [hη, abs_zero, mul_zero, mul_zero] at this
    rw [sub_eq_zero.1 (abs_nonpos_iff.1 h), sub_self, abs_zero]
    positivity
  · have hsI := hSp hη
    have hd : |SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 - s p.1| ≤
        ((n : ℝ) + 1) * (|t| * C) := by
      refine hp.2.2.1.trans ?_
      gcongr
    have hσI : SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ∈ Icc (u - δ) (v + δ) := by
      rw [abs_le] at hd
      exact ⟨by linarith [hsI.1, hd.1], by linarith [hsI.2, hd.2]⟩
    have hδ0 : 0 ≤ δ := le_trans (by positivity) htδ
    have hsI' : s p.1 ∈ Icc (u - δ) (v + δ) := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    exact (aux_r1_mvt (H.hconc b hb).1 hL hsI' hσI).trans
      (mul_le_mul_of_nonneg_left hd hL0)

/-- `delta_abs_le` for perturbations supported on a band. -/
lemma lcb_delta_abs_le {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {u v δ : ℝ}
    (htδ : ((n : ℝ) + 1) * (|t| * C) ≤ δ) (hS : ∀ᵐ p ∂M.ν, η p ≠ 0 → s p.1 ∈ Icc u v)
    {b : ℝ} (hb : b ∈ M.A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ Icc (u - δ) (v + δ), |deriv (fun w => M.H w b) w| ≤ L) :
    |M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
      M.agentEU (payoffOnly s) b| ≤ L * (((n : ℝ) + 1) * (|t| * C)) := by
  rw [H.agentEU_sub (H.pert_inClass hηm hC hn ht) hb]
  have hbound : ∀ᵐ p ∂M.ν, ‖(M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b -
      M.H (s p.1) b) * M.f p.1 p.2 b‖ ≤ L * (((n : ℝ) + 1) * (|t| * C)) * M.f p.1 p.2 b := by
    filter_upwards [H.lcb_pert_diff_bound hC hn ht htδ hS hb hL0 hL, H.support hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp]
    exact mul_le_mul_of_nonneg_right hp hfp.le
  have := norm_integral_le_of_norm_le ((H.hdens b hb).1.const_mul _) hbound
  rwa [integral_const_mul, (H.hdens b hb).2, mul_one, Real.norm_eq_abs] at this

/-- `far_excluded` for a perturbation supported on a band where `RouteF` holds. -/
lemma lcb_far_excluded {u v δ : ℝ} (hδ : 0 < δ) (hRF : lcRouteFOn M a (u - δ) (v + δ))
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (hS : ∀ᵐ p ∂M.ν, η p ≠ 0 → s p.1 ∈ Icc u v) : lcFarExcl M s a η := by
  intro ρ hρ
  obtain ⟨L, hL⟩ := hRF ρ hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + L' * K * C + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  refine ⟨min (min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q))) (δ / (K * (C + 1))),
    by positivity, fun t ht b hb hab => ?_⟩
  have ht0 : |t| ≤ min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q)) := ht.trans (min_le_left _ _)
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht0.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have ht2 : Q * |t| ≤ δ₀ / 2 := by
    have := ht0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hta := abs_nonneg t
  have htδ : ((n : ℝ) + 1) * (|t| * C) ≤ δ := by
    have h := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    have : K * (|t| * C) ≤ |t| * (K * (C + 1)) := by nlinarith
    linarith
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
    have hLKC : 0 ≤ L' * K * C := by positivity
    have h2 : (|C'| + C) * |t| ≤ Q * |t| := mul_le_mul_of_nonneg_right (by linarith) hta
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · have hab' : a + ρ ≤ b := by
      rw [abs_of_nonneg (by linarith)] at hab; linarith
    have hLb : ∀ w ∈ Icc (u - δ) (v + δ), |deriv (fun w => M.H w b) w| ≤ L' :=
      fun w hw => (hL w hw b hb hab').trans (le_max_left _ _)
    have := H.lcb_delta_abs_le hηm hC hn ht1 htδ hS hb hL'0 hLb
    have h3 := (le_abs_self _).trans this
    have h4 : L' * (K * (|t| * C)) + C * |t| ≤ Q * |t| := by
      have : L' * (K * (|t| * C)) = L' * K * C * |t| := by ring
      rw [this]; nlinarith [abs_nonneg C']
    linarith

/-- The reference's `trichotomy`, run on `ν` restricted to a measurable set `S` of states on
which (16) fails. The directions it returns vanish off `S`. -/
lemma lcb_trichotomy {S : Set (ℝ × Y)} (hSm : MeasurableSet S)
    (hno16 : ¬ ∃ hbar : ℝ → ℝ, ∀ᵐ p ∂M.ν.restrict S,
      M.fa p.1 p.2 a / M.f p.1 p.2 a = hbar p.1) :
    (∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) ∧
      (∀ p, p ∉ S → η p = 0) ∧
      0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν ∧
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 0 ∧
      ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) ∨
    ((∃ α : ℝ, ∀ᵐ p ∂M.ν.restrict S, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) ∧
      ∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) ∧
      (∀ p, p ∉ S → η p = 0) ∧
      ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0 ∧
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1) := by
  classical
  set μ := M.ν.restrict S with hμ
  have hμle : μ ≤ M.ν := Measure.restrict_le_self
  set E := auxR1Good M s a D with hEdef
  have hE : Monotone E := H.good_mono
  set mrs : ℝ → ℝ := fun x => SignalModel.auxGenMrs (M.auxR1Shadow a) s x with hmrs
  have hres : ∀ n, μ.restrict (E n) ≤ M.ν.restrict (E n) :=
    fun n => Measure.restrict_mono subset_rfl hμle
  have hw₁ : ∀ n, IntegrableOn (fun p : ℝ × Y => M.f p.1 p.2 a) (E n) μ :=
    fun n => ((H.hdens a H.haA).1.integrableOn (s := E n)).mono_measure hμle
  have hw₂ : ∀ n, IntegrableOn (fun p : ℝ × Y => M.fa p.1 p.2 a +
      auxR1Kappa M s a p.1 * M.f p.1 p.2 a) (E n) μ := by
    intro n
    refine Integrable.mono_measure ?_ (hres n)
    refine H.hreg.1.integrableOn.add ?_
    refine Integrable.bdd_mul (c := ((n : ℝ) + 1) ^ 2) (H.hdens a H.haA).1.restrict
      H.aemeas_kappa.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact H.good_kappa hp
  have hw₃ : ∀ n, IntegrableOn (fun p : ℝ × Y => mrs p.1 * M.f p.1 p.2 a) (E n) μ := by
    intro n
    refine Integrable.mono_measure ?_ (hres n)
    refine Integrable.bdd_mul (c := (n : ℝ) + 1) (H.hdens a H.haA).1.restrict
      H.aemeas_mrs.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact hp.1.2.2.2.2.1
  have hsupp : ∀ᵐ p ∂μ, 0 < M.f p.1 p.2 a := ae_restrict_of_ae (H.support H.haA)
  have hw₁0 : ¬ ((fun p : ℝ × Y => M.f p.1 p.2 a) =ᵐ[μ] 0) := by
    intro h
    apply hno16
    refine ⟨fun _ => 0, ?_⟩
    filter_upwards [h] with p hp
    simp only [Pi.zero_apply] at hp
    simp [hp]
  have hno : ∀ c₁ c₃ : ℝ, ¬ ((fun p : ℝ × Y => M.fa p.1 p.2 a +
      auxR1Kappa M s a p.1 * M.f p.1 p.2 a) =ᵐ[μ]
        fun p => c₁ * M.f p.1 p.2 a + c₃ * (mrs p.1 * M.f p.1 p.2 a)) := by
    intro c₁ c₃ h
    apply hno16
    refine ⟨fun x => c₁ + c₃ * mrs x - auxR1Kappa M s a x, ?_⟩
    filter_upwards [h, hsupp] with p hp hfp
    rw [div_eq_iff hfp.ne']
    linarith
  -- From a test function of `μ` to a function on the whole space that vanishes off `S`.
  have hlift : ∀ η ∈ auxGenTest μ E hE, ∃ C : ℝ, ∃ n : ℕ,
      AEStronglyMeasurable (S.indicator η) M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |S.indicator η p| ≤ C) ∧
      (∀ᵐ p ∂M.ν, p ∉ E n → S.indicator η p = 0) ∧ (∀ p, p ∉ S → S.indicator η p = 0) := by
    rintro η ⟨hm, ⟨C, hC⟩, ⟨n, hn⟩⟩
    refine ⟨max C 0, n, (aestronglyMeasurable_indicator_iff hSm).2 hm, le_max_right _ _,
      ?_, ?_, fun p hp => by simp [Set.indicator, hp]⟩
    · filter_upwards [(ae_restrict_iff' hSm).1 hC] with p hp
      by_cases hpS : p ∈ S
      · simp only [Set.indicator, hpS, if_true]
        rw [← Real.norm_eq_abs]; exact (hp hpS).trans (le_max_left _ _)
      · simp [Set.indicator, hpS]
    · filter_upwards [(ae_restrict_iff' hSm).1 hn] with p hp hpE
      by_cases hpS : p ∈ S
      · simp only [Set.indicator, hpS, if_true]; exact hp hpS hpE
      · simp [Set.indicator, hpS]
  have hint : ∀ (η w : ℝ × Y → ℝ),
      ∫ p, S.indicator η p * w p ∂M.ν = ∫ p, η p * w p ∂μ := by
    intro η w
    have e : (fun p => S.indicator η p * w p) = S.indicator (fun p => η p * w p) := by
      funext p
      by_cases hpS : p ∈ S <;> simp [Set.indicator, hpS]
    rw [e, integral_indicator hSm]
  rcases aux_r1_trichotomy hE (fun n => (H.good_null n).mono hμle) (ae_restrict_of_ae H.good_cover)
      hw₁ hw₂ hw₃ hw₁0 hno with
    ⟨η, hηT, h1, h2, h3⟩ | ⟨⟨α, hα⟩, η, hηT, h1, h2⟩
  · left
    obtain ⟨C, n, hm, hC0, hC, hn, hoff⟩ := hlift η hηT
    refine ⟨S.indicator η, C, n, hm, hC0, hC, hn, hoff, ?_, ?_, ?_⟩
    · rw [hint]; exact h1
    · rw [hint]; exact h2
    · have e : (fun p : ℝ × Y => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 *
          S.indicator η p * M.f p.1 p.2 a) =
          fun p => S.indicator η p * (mrs p.1 * M.f p.1 p.2 a) := by funext p; ring
      rw [e, hint]; exact h3
  · right
    refine ⟨⟨α, ?_⟩, ?_⟩
    · filter_upwards [hα, hsupp] with p hp hfp
      have : (mrs p.1 - α) * M.f p.1 p.2 a = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hfp.ne'
    · obtain ⟨C, n, hm, hC0, hC, hn, hoff⟩ := hlift η hηT
      refine ⟨S.indicator η, C, n, hm, hC0, hC, hn, hoff, ?_, ?_⟩
      · rw [hint]; exact h1
      · rw [hint]; exact h2

end AuxR1Setup

/-- **Safe informative band.** A measurable set `S` of states on which (16) fails, whose pay
lies a.e. in `[u, v]`, with `RouteF` on `[u − δ, v + δ]`; and, if the shadow marginal rate of
substitution is a.e. constant on `S`, it is a.e. constant everywhere. -/
def SafeInformativeBand (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (S : Set (ℝ × Y)) (u v δ : ℝ), MeasurableSet S ∧ 0 < δ ∧
    (∀ᵐ p ∂M.ν, p ∈ S → s p.1 ∈ Icc u v) ∧ M.lcRouteFOn a (u - δ) (v + δ) ∧
    (¬ ∃ hbar : ℝ → ℝ, ∀ᵐ p ∂M.ν.restrict S, M.fa p.1 p.2 a / M.f p.1 p.2 a = hbar p.1) ∧
    ((∃ α : ℝ, ∀ᵐ p ∂M.ν.restrict S, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) →
      ∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α)

/-- R1 from `RouteE`, `RouteI` and a safe informative band (no `RouteF`). -/
lemma lc_dominates_of_safeBand (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a) (hSB : M.SafeInformativeBand s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨S, u, v, δ, hSm, hδ, hSs, hRF, hno16, hmrs⟩ := hSB
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  have hsupp : ∀ η : ℝ × Y → ℝ, (∀ p, p ∉ S → η p = 0) →
      ∀ᵐ p ∂M.ν, η p ≠ 0 → s p.1 ∈ Icc u v := by
    intro η hoff
    filter_upwards [hSs] with p hp hηp
    by_cases hpS : p ∈ S
    · exact hp hpS
    · exact absurd (hoff p hpS) hηp
  rcases H.lcb_trichotomy hSm hno16 with
    ⟨η, C, n, hm, hC0, hC, hn, hoff, h1, h2, h3⟩ |
    ⟨hαS, η, C, n, hm, hC0, hC, hn, hoff, h1, h2⟩
  · exact H.lc_dominates_caseA hRE hRI
      (H.lcb_far_excluded hδ hRF hm hC0 hC hn (hsupp η hoff)) hm hC0 hC hn h1 h2 h3
  · obtain ⟨α, hα⟩ := hmrs hαS
    exact H.lc_dominates_caseC hRE hRI hα
      (H.lcb_far_excluded hδ hRF hm hC0 hC hn (hsupp η hoff)) hm hC0 hC hn h1 h2

end GeneralSignalModel

end Papers.Holmstrom1979

namespace HolmstromProofs.H79R1

open Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

/-- **Alternative proposal (adds hypotheses, flagged):** R1 with a bounded payoff and a safe
informative band (`SafeInformativeBand`); no `RouteF`. `hX` and `hSB` are **not** in the
paper. -/
theorem of_boundedPayoff_of_safeBand (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hSB : M.SafeInformativeBand s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  exact M.lc_dominates_of_safeBand hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
    hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf (H.routeE_of_bounded hX)
    (H.routeI_of_bounded hX) hSB

/-- In the example of `H79R1RouteF.lean` (`H(w, b) = −exp(b(1−w)) − b`, `A = (1, ∞)`, `a = 2`),
where `RouteF` fails, `RouteF` does hold on every band `[3/2, hi]` above the cliff `w = 1`:
`∂H/∂w = b·exp(b(1−w)) ≤ b·exp(−b/2) ≤ 2`. -/
lemma exModel_routeFOn (hi : ℝ) : H79R1RouteF.exModel.lcRouteFOn 2 (3 / 2) hi := by
  intro ρ _
  refine ⟨2, fun w hw b hb _ => ?_⟩
  have hb1 : (1 : ℝ) < b := hb
  show |deriv (fun w => H79R1RouteF.exH w b) w| ≤ 2
  rw [(H79R1RouteF.exH_hasDerivAt_w b w).deriv]
  have hpos : 0 < b * Real.exp (b * (1 - w)) := by
    have := Real.exp_pos (b * (1 - w)); positivity
  rw [abs_of_pos hpos]
  have h1 : Real.exp (b * (1 - w)) ≤ Real.exp (-(b / 2)) :=
    Real.exp_le_exp.2 (by nlinarith [hw.1])
  have h2 : b / 2 + 1 ≤ Real.exp (b / 2) := Real.add_one_le_exp (b / 2)
  have h3 : Real.exp (-(b / 2)) * Real.exp (b / 2) = 1 := by rw [← Real.exp_add]; simp
  have hE : 0 < Real.exp (-(b / 2)) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_left h2 hE.le
  calc b * Real.exp (b * (1 - w)) ≤ b * Real.exp (-(b / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ 2 := by nlinarith

end HolmstromProofs.H79R1
