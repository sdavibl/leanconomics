/-
`H79-R1` — unbounded payoff: `RouteE` and `RouteI` from a **local likelihood-ratio bound**.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 14.

With a bounded payoff the reference obtains `RouteE` (upper semicontinuity of `EU_s` near `a`)
and `RouteI` (integrability of `G(x − s)·f(·, b)` near `a`) from the boundedness of `H(s, ·)` and
`G(x − s)`. Every lemma on far actions in this project (`lc_dominates_of_routeFAbove`,
`lc_dominates_of_safeBand`, `lch_dominates`, `lcm_dominates`) takes `RouteE` and `RouteI` as
hypotheses and **never** uses the bound on the payoff otherwise. So the payoff bound can be
replaced by any hypothesis that gives the two routes.

`LocalLikelihoodRatioBound`: for actions `b, b'` close to `a`, `f(·, b') ≤ K·f(·, b)` a.e. The
likelihood ratio between nearby actions is bounded. Then:

* `RouteI`: `|G(x − s)·f(·, b)| ≤ K·|G(x − s)·f(·, a)|`, integrable by feasibility of `(s, a)`;
* `RouteE`: for `b` in a window `[a − ρ, a + ρ]`, `H(s, a + ρ) ≤ H(s, b) ≤ H(s, a − ρ)`, so
  `|H(s, b)·f(·, b)| ≤ K·(|H(s, a − ρ)·f(·, a − ρ)| + |H(s, a + ρ)·f(·, a + ρ)|)`, integrable
  because `s` is in the class. Dominated convergence gives continuity of `EU_s` on the window.

Declarations with the `lcu` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
-/
import HolmstromProofs.H79R1BelowCliff

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- Near `a` the likelihood ratio between actions is bounded: for `b, b'` within `r` of `a`,
`f(·, b') ≤ K·f(·, b)` a.e. -/
def LocalLikelihoodRatioBound (M : GeneralSignalModel Y) (a : ℝ) : Prop :=
  ∃ r > 0, ∃ K : ℝ, ∀ b ∈ M.A, |b - a| ≤ r → ∀ b' ∈ M.A, |b' - a| ≤ r →
    ∀ᵐ p ∂M.ν, M.f p.1 p.2 b' ≤ K * M.f p.1 p.2 b

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- `RouteI` from a local likelihood-ratio bound. -/
lemma lcu_routeI (hL : M.LocalLikelihoodRatioBound a) : auxR1RouteI M s a := by
  intro _ _
  obtain ⟨r, hr, K, hK⟩ := hL
  have hm : AEStronglyMeasurable (fun p : ℝ × Y => M.G (p.1 - s p.1)) M.ν :=
    (H.hGconc.1.continuous.measurable.comp_aemeasurable
      (measurable_fst.aemeasurable.sub H.hsm)).aestronglyMeasurable
  have hia : Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 a) M.ν := H.hsb.1.2.1
  refine ⟨r, hr, fun b hb _ hbr => ?_⟩
  refine Integrable.mono' (hia.norm.const_mul K)
    (hm.mul (H.hdens b hb).1.aestronglyMeasurable) ?_
  filter_upwards [hK a H.haA (by simp [hr.le]) b hb hbr.le, H.support hb, H.support H.haA]
    with p hp hfb hfa
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfb, Real.norm_eq_abs, abs_mul, abs_of_pos hfa]
  have := abs_nonneg (M.G (p.1 - s p.1))
  nlinarith

/-- `RouteE` from a local likelihood-ratio bound, by dominated convergence. -/
lemma lcu_routeE (hL : M.LocalLikelihoodRatioBound a) : auxR1RouteE M s a := by
  obtain ⟨r, hr, K, hK⟩ := hL
  obtain ⟨ρ₀, hρ₀, hsub⟩ := H.window
  set ρ : ℝ := min ρ₀ r with hρ
  have hρpos : 0 < ρ := lt_min hρ₀ hr
  have hρρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρr : ρ ≤ r := min_le_right _ _
  have hwin : Icc (a - ρ) (a + ρ) ⊆ M.A := fun b hb =>
    hsub ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hlo : a - ρ ∈ M.A := hwin ⟨le_rfl, by linarith⟩
  have hhi : a + ρ ∈ M.A := hwin ⟨by linarith, le_rfl⟩
  have hlo_r : |a - ρ - a| ≤ r := by
    rw [show a - ρ - a = -ρ by ring, abs_neg, abs_of_pos hρpos]; exact hρr
  have hhi_r : |a + ρ - a| ≤ r := by
    rw [show a + ρ - a = ρ by ring, abs_of_pos hρpos]; exact hρr
  have hanti := M.aux_r1_strictAntiOn H.hA H.hH2
  set g : ℝ × Y → ℝ := fun p =>
    K * (|M.H (s p.1) (a - ρ) * M.f p.1 p.2 (a - ρ)| +
      |M.H (s p.1) (a + ρ) * M.f p.1 p.2 (a + ρ)|) with hg
  have hgi : Integrable g M.ν :=
    ((H.hsb.1.1.2 _ hlo).abs.add (H.hsb.1.1.2 _ hhi).abs).const_mul K
  have hbound : ∀ b ∈ Icc (a - ρ) (a + ρ),
      ∀ᵐ p ∂M.ν, ‖M.H (s p.1) b * M.f p.1 p.2 b‖ ≤ g p := by
    intro b hb
    have hbA := hwin hb
    have hbr : |b - a| ≤ r := by
      rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
    filter_upwards [hK _ hlo hlo_r b hbA hbr, hK _ hhi hhi_r b hbA hbr, H.support hbA,
      H.support hlo, H.support hhi] with p h1 h2 hfb hflo hfhi
    have u1 : M.H (s p.1) b ≤ M.H (s p.1) (a - ρ) :=
      (hanti (s p.1)).antitoneOn hlo hbA hb.1
    have u2 : M.H (s p.1) (a + ρ) ≤ M.H (s p.1) b :=
      (hanti (s p.1)).antitoneOn hbA hhi hb.2
    have hHb : |M.H (s p.1) b| ≤ |M.H (s p.1) (a - ρ)| + |M.H (s p.1) (a + ρ)| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (M.H (s p.1) (a + ρ)), abs_nonneg (M.H (s p.1) (a - ρ))]
      · linarith [le_abs_self (M.H (s p.1) (a - ρ)), abs_nonneg (M.H (s p.1) (a + ρ))]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfb, hg]
    simp only
    rw [abs_mul, abs_mul, abs_of_pos hflo, abs_of_pos hfhi]
    have e1 := abs_nonneg (M.H (s p.1) (a - ρ))
    have e2 := abs_nonneg (M.H (s p.1) (a + ρ))
    have k1 : |M.H (s p.1) (a - ρ)| * M.f p.1 p.2 b ≤
        |M.H (s p.1) (a - ρ)| * (K * M.f p.1 p.2 (a - ρ)) :=
      mul_le_mul_of_nonneg_left h1 e1
    have k2 : |M.H (s p.1) (a + ρ)| * M.f p.1 p.2 b ≤
        |M.H (s p.1) (a + ρ)| * (K * M.f p.1 p.2 (a + ρ)) :=
      mul_le_mul_of_nonneg_left h2 e2
    have k3 : |M.H (s p.1) b| * M.f p.1 p.2 b ≤
        (|M.H (s p.1) (a - ρ)| + |M.H (s p.1) (a + ρ)|) * M.f p.1 p.2 b :=
      mul_le_mul_of_nonneg_right hHb hfb.le
    nlinarith
  refine ⟨ρ / 2, by positivity, fun b₀ hb₀ _ hab => ?_⟩
  refine ContinuousWithinAt.upperSemicontinuousWithinAt ?_
  have hevK : ∀ᶠ b in 𝓝[M.A] b₀, b ∈ Icc (a - ρ) (a + ρ) ∧ b ∈ M.A := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin
    exact Icc_mem_nhds (by linarith [(abs_lt.1 hab).1]) (by linarith [(abs_lt.1 hab).2])
  unfold agentEU
  refine continuousWithinAt_of_dominated (bound := g)
    (hevK.mono fun b hb => ((H.aemeas_H hb.2 H.hsm).aestronglyMeasurable.mul
      (H.hdens b hb.2).1.aestronglyMeasurable))
    (hevK.mono fun b hb => hbound b hb.1) hgi ?_
  exact Eventually.of_forall fun p =>
    ((H.hH2 _ b₀ hb₀).1.continuousWithinAt).mul
      ((H.hderiv b₀ hb₀).2 p.1 p.2).1.continuousWithinAt

end AuxR1Setup

/-- The agent's utility at the pay of `s` is bounded for actions near `a`. Holds, for example,
for a utility bounded on `[c, ∞)` (CARA), whatever the payoff. -/
def UtilityBoundedNear (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ ρ > 0, ∃ Cg : ℝ, ∀ b ∈ Icc (a - ρ) (a + ρ), ∀ᵐ p ∂M.ν, |M.H (s p.1) b| ≤ Cg

/-- The principal's utility `G(x − s)·f(·, b)` is integrable for actions near `a`. -/
def PrincipalIntegrableNear (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ r > 0, ∀ b ∈ M.A, |b - a| < r →
    Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν

/-- The agent's utility at the contract is bounded **below** near `a` (for instance `H(·, b)`
nondecreasing and `s ≥ c`). -/
def UtilityLowerBoundedNear (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ ρ > 0, ∃ L₀ : ℝ, ∀ b ∈ Icc (a - ρ) (a + ρ), ∀ᵐ p ∂M.ν, L₀ ≤ M.H (s p.1) b

/-- The **upper tail** of the agent's utility at the contract is uniformly integrable near `a`:
`∫ (H(s, b) − M₀)⁺ f(·, b)` is small, uniformly in `b`, for `M₀` large. It holds, for instance,
when `E_b[H(s, b)^{1+δ}]` is bounded near `a`; it allows `H` unbounded above (log, root utility)
with an unbounded payoff. -/
def UtilityUpperTailUI (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ ρ > 0, ∀ ε > 0, ∃ M₀ : ℝ, ∀ b ∈ M.A, b ∈ Icc (a - ρ) (a + ρ) →
    ∫ p, max (M.H (s p.1) b - M₀) 0 * M.f p.1 p.2 b ∂M.ν ≤ ε

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- `RouteE` from a utility bounded below with a uniformly integrable upper tail. The truncation
`min(H(s, b), M₀)` is bounded, so its expected value is continuous in `b` (the reference's
`aux_r1_moving_integral`, Scheffé); the tail adds at most `ε`. Hence upper semicontinuity. -/
lemma lcu_routeE_of_tail (hL : M.UtilityLowerBoundedNear s a) (hT : M.UtilityUpperTailUI s a) :
    auxR1RouteE M s a := by
  obtain ⟨ρL, hρL, L₀, hL₀⟩ := hL
  obtain ⟨ρT, hρT, hT⟩ := hT
  obtain ⟨ρw, hρw, hsub'⟩ := H.window
  set ρ₀ : ℝ := min ρw (min ρL ρT) with hρ₀def
  have hρ₀ : 0 < ρ₀ := by positivity
  have h1 : ρ₀ ≤ ρw := min_le_left _ _
  have h2 : ρ₀ ≤ ρL := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ₀ ≤ ρT := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc (a - ρ₀) (a + ρ₀) ⊆ M.A := fun b hb =>
    hsub' ⟨by linarith [hb.1], by linarith [hb.2]⟩
  refine ⟨ρ₀ / 2, by positivity, fun b₀ hb₀ _ hab => ?_⟩
  have hb₀K : b₀ ∈ Icc (a - ρ₀) (a + ρ₀) :=
    ⟨by linarith [(abs_lt.1 hab).1], by linarith [(abs_lt.1 hab).2]⟩
  have hevK : ∀ᶠ b in 𝓝[M.A] b₀, b ∈ Icc (a - ρ₀) (a + ρ₀) ∧ b ∈ M.A := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin
    exact Icc_mem_nhds (by linarith [(abs_lt.1 hab).1]) (by linarith [(abs_lt.1 hab).2])
  intro y hy
  set δ : ℝ := y - M.agentEU (payoffOnly s) b₀ with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨M₀, hM₀⟩ := hT (δ / 3) (by positivity)
  set T : ℝ → ℝ × Y → ℝ := fun b p => min (M.H (s p.1) b) M₀ with hTdef
  set F : ℝ → ℝ × Y → ℝ := fun b p => M.f p.1 p.2 b with hF
  set Cb : ℝ := |L₀| + |M₀| with hCb
  have hLK : ∀ b ∈ Icc (a - ρ₀) (a + ρ₀), ∀ᵐ p ∂M.ν, L₀ ≤ M.H (s p.1) b := fun b hb =>
    hL₀ b ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hTb : ∀ b ∈ Icc (a - ρ₀) (a + ρ₀), ∀ᵐ p ∂M.ν, |T b p| ≤ Cb := by
    intro b hb
    filter_upwards [hLK b hb] with p hp
    simp only [hTdef]
    have i1 := neg_abs_le L₀
    have i2 := le_abs_self M₀
    have i3 := neg_abs_le M₀
    have i4 := abs_nonneg L₀
    have i5 := abs_nonneg M₀
    rcases le_total (M.H (s p.1) b) M₀ with h | h
    · rw [min_eq_left h, abs_le]; constructor <;> linarith
    · rw [min_eq_right h, abs_le]; constructor <;> linarith
  have hTm : ∀ b ∈ M.A, AEStronglyMeasurable (T b) M.ν := fun b hb =>
    ((H.aemeas_H hb H.hsm).min aemeasurable_const).aestronglyMeasurable
  have hTint : ∀ b ∈ Icc (a - ρ₀) (a + ρ₀), ∀ b' ∈ M.A,
      Integrable (fun p => T b p * F b' p) M.ν := by
    intro b hb b' hb'
    exact (H.hdens b' hb').1.bdd_mul (hTm b (hsub hb)) (c := Cb)
      ((hTb b hb).mono fun p hp => by rwa [Real.norm_eq_abs])
  have key := aux_r1_moving_integral (μ := M.ν) (A := M.A) (b₀ := b₀) (C := Cb) (g := T)
    (F := F)
    (hevK.mono fun b hb => (H.hdens b hb.2).1) (H.hdens b₀ hb₀).1
    (hevK.mono fun b hb => (H.support hb.2).mono fun p hp => hp.le)
    (hevK.mono fun b hb => by simp only [hF]; rw [(H.hdens b hb.2).2, (H.hdens b₀ hb₀).2])
    (Eventually.of_forall fun p => ((H.hderiv b₀ hb₀).2 p.1 p.2).1.continuousWithinAt)
    (hevK.mono fun b hb => hTint b hb.1 b hb.2) (hevK.mono fun b hb => hTint b hb.1 b₀ hb₀)
    (hTint b₀ hb₀K b₀ hb₀) (hevK.mono fun b hb => hTb b hb.1) (hTb b₀ hb₀K)
    (hevK.mono fun b hb => ((hTm b hb.2).sub (hTm b₀ hb₀)).mul
      (H.hdens b₀ hb₀).1.aestronglyMeasurable)
    (Eventually.of_forall fun p =>
      ((H.hH2 (s p.1) b₀ hb₀).1.continuousWithinAt).min continuousWithinAt_const)
  have hevI : ∀ᶠ b in 𝓝[M.A] b₀,
      ∫ p, T b p * F b p ∂M.ν < ∫ p, T b₀ p * F b₀ p ∂M.ν + δ / 3 :=
    key.eventually (eventually_lt_nhds (by linarith))
  have hdec : ∀ b ∈ Icc (a - ρ₀) (a + ρ₀), b ∈ M.A → M.agentEU (payoffOnly s) b =
      ∫ p, T b p * F b p ∂M.ν + ∫ p, max (M.H (s p.1) b - M₀) 0 * M.f p.1 p.2 b ∂M.ν := by
    intro b hbK hb
    have hgi : Integrable (fun p => M.H (s p.1) b * M.f p.1 p.2 b) M.ν := H.hsb.1.1.2 b hb
    have hTi := hTint b hbK b hb
    have htail : Integrable (fun p => max (M.H (s p.1) b - M₀) 0 * M.f p.1 p.2 b) M.ν := by
      refine (hgi.sub hTi).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.sub_apply, hTdef, hF]
      rcases le_total (M.H (s p.1) b) M₀ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    rw [← integral_add hTi htail]
    show ∫ p, M.H (s p.1) b * M.f p.1 p.2 b ∂M.ν = _
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hTdef, hF]
    rcases le_total (M.H (s p.1) b) M₀ with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have htail0 : 0 ≤ ∫ p, max (M.H (s p.1) b₀ - M₀) 0 * M.f p.1 p.2 b₀ ∂M.ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [H.support hb₀] with p hp
    exact mul_nonneg (le_max_right _ _) hp.le
  have hd0 := hdec b₀ hb₀K hb₀
  filter_upwards [hevI, hevK] with b hbI hbK
  rw [hdec b hbK.1 hbK.2]
  have ht := hM₀ b hbK.2 ⟨by linarith [hbK.1.1], by linarith [hbK.1.2]⟩
  linarith

/-- `RouteE` from a uniformly integrable **upper** tail alone. Write
`H = max(min(H, M₀), −K) + (H − M₀)⁺ − (−K − H)⁺`. The truncation is bounded (Scheffé), the upper
tail is small uniformly in `b`, and the lower tail enters with a minus sign at `b` and needs to
be small only at `b₀` itself, which dominated convergence gives from integrability at `b₀`. -/
lemma lcu_routeE_of_upperTail (hT : M.UtilityUpperTailUI s a) : auxR1RouteE M s a := by
  obtain ⟨ρT, hρT, hT⟩ := hT
  obtain ⟨ρw, hρw, hsub'⟩ := H.window
  set ρ₀ : ℝ := min ρw ρT with hρ₀def
  have hρ₀ : 0 < ρ₀ := lt_min hρw hρT
  have h1 : ρ₀ ≤ ρw := min_le_left _ _
  have h3 : ρ₀ ≤ ρT := min_le_right _ _
  refine ⟨ρ₀ / 2, by positivity, fun b₀ hb₀ _ hab => ?_⟩
  have hevK : ∀ᶠ b in 𝓝[M.A] b₀, b ∈ Icc (a - ρ₀) (a + ρ₀) ∧ b ∈ M.A := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin
    exact Icc_mem_nhds (by linarith [(abs_lt.1 hab).1]) (by linarith [(abs_lt.1 hab).2])
  intro y hy
  set δ : ℝ := y - M.agentEU (payoffOnly s) b₀ with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨M₀, hM₀⟩ := hT (δ / 3) (by positivity)
  have hgi0 : Integrable (fun p => M.H (s p.1) b₀ * M.f p.1 p.2 b₀) M.ν := H.hsb.1.1.2 b₀ hb₀
  have hneg : Tendsto (fun n : ℕ => ∫ p, max (-(n : ℝ) - M.H (s p.1) b₀) 0 * M.f p.1 p.2 b₀ ∂M.ν)
      atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := M.ν)
      (F := fun (n : ℕ) p => max (-(n : ℝ) - M.H (s p.1) b₀) 0 * M.f p.1 p.2 b₀)
      (f := fun _ => (0 : ℝ)) (fun p => |M.H (s p.1) b₀ * M.f p.1 p.2 b₀|)
      (fun n => ((((H.aemeas_H hb₀ H.hsm).const_sub _).max aemeasurable_const).mul
        (H.hdens b₀ hb₀).1.aemeasurable).aestronglyMeasurable)
      hgi0.abs
      (fun n => by
        filter_upwards [H.support hb₀] with p hp
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg (le_max_right _ _)]
        refine mul_le_mul_of_nonneg_right (max_le ?_ (abs_nonneg _)) hp.le
        have := neg_abs_le (M.H (s p.1) b₀)
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      (Eventually.of_forall fun p => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-M.H (s p.1) b₀)]
          with n hn
        rw [max_eq_right (by linarith), zero_mul])
    simpa using this
  obtain ⟨n, hn1, hn2⟩ := ((hneg.eventually (eventually_le_nhds
    (show (0 : ℝ) < δ / 3 by positivity))).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (-M₀) 0))).exists
  set K : ℝ := (n : ℝ) with hK
  have hK0 : 0 ≤ K := le_trans (le_max_right _ _) hn2
  have hKM : -M₀ ≤ K := le_trans (le_max_left _ _) hn2
  have hid : ∀ h : ℝ, h = max (min h M₀) (-K) + max (h - M₀) 0 - max (-K - h) 0 := by
    intro h
    rcases le_total h (-K) with c1 | c1
    · have e1 : min h M₀ = h := min_eq_left (by linarith)
      have e2 : max h (-K) = -K := max_eq_right c1
      have e3 : max (h - M₀) 0 = 0 := max_eq_right (by linarith)
      have e4 : max (-K - h) 0 = -K - h := max_eq_left (by linarith)
      rw [e1, e2, e3, e4]; ring
    · rcases le_total h M₀ with c2 | c2
      · have e1 : min h M₀ = h := min_eq_left c2
        have e2 : max h (-K) = h := max_eq_left c1
        have e3 : max (h - M₀) 0 = 0 := max_eq_right (by linarith)
        have e4 : max (-K - h) 0 = 0 := max_eq_right (by linarith)
        rw [e1, e2, e3, e4]; ring
      · have e1 : min h M₀ = M₀ := min_eq_right c2
        have e2 : max M₀ (-K) = M₀ := max_eq_left (by linarith)
        have e3 : max (h - M₀) 0 = h - M₀ := max_eq_left (by linarith)
        have e4 : max (-K - h) 0 = 0 := max_eq_right (by linarith)
        rw [e1, e2, e3, e4]; ring
  set T : ℝ → ℝ × Y → ℝ := fun b p => max (min (M.H (s p.1) b) M₀) (-K) with hTdef
  set F : ℝ → ℝ × Y → ℝ := fun b p => M.f p.1 p.2 b with hF
  set Cb : ℝ := |M₀| + K with hCb
  have hTb : ∀ b p, |T b p| ≤ Cb := by
    intro b p
    simp only [hTdef]
    rw [abs_le]
    constructor
    · linarith [le_max_right (min (M.H (s p.1) b) M₀) (-K), abs_nonneg M₀]
    · exact max_le (by linarith [min_le_right (M.H (s p.1) b) M₀, le_abs_self M₀])
        (by linarith [abs_nonneg M₀])
  have hTm : ∀ b ∈ M.A, AEStronglyMeasurable (T b) M.ν := fun b hb =>
    (((H.aemeas_H hb H.hsm).min aemeasurable_const).max aemeasurable_const).aestronglyMeasurable
  have hTint : ∀ b ∈ M.A, ∀ b' ∈ M.A, Integrable (fun p => T b p * F b' p) M.ν := by
    intro b hb b' hb'
    exact (H.hdens b' hb').1.bdd_mul (hTm b hb) (c := Cb)
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hTb b p)
  have key := aux_r1_moving_integral (μ := M.ν) (A := M.A) (b₀ := b₀) (C := Cb) (g := T)
    (F := F)
    (hevK.mono fun b hb => (H.hdens b hb.2).1) (H.hdens b₀ hb₀).1
    (hevK.mono fun b hb => (H.support hb.2).mono fun p hp => hp.le)
    (hevK.mono fun b hb => by simp only [hF]; rw [(H.hdens b hb.2).2, (H.hdens b₀ hb₀).2])
    (Eventually.of_forall fun p => ((H.hderiv b₀ hb₀).2 p.1 p.2).1.continuousWithinAt)
    (hevK.mono fun b hb => hTint b hb.2 b hb.2) (hevK.mono fun b hb => hTint b hb.2 b₀ hb₀)
    (hTint b₀ hb₀ b₀ hb₀) (Eventually.of_forall fun b => Eventually.of_forall fun p => hTb b p)
    (Eventually.of_forall fun p => hTb b₀ p)
    (hevK.mono fun b hb => ((hTm b hb.2).sub (hTm b₀ hb₀)).mul
      (H.hdens b₀ hb₀).1.aestronglyMeasurable)
    (Eventually.of_forall fun p =>
      (((H.hH2 (s p.1) b₀ hb₀).1.continuousWithinAt).min continuousWithinAt_const).max
        continuousWithinAt_const)
  have hevI : ∀ᶠ b in 𝓝[M.A] b₀,
      ∫ p, T b p * F b p ∂M.ν < ∫ p, T b₀ p * F b₀ p ∂M.ν + δ / 3 :=
    key.eventually (eventually_lt_nhds (by linarith))
  have hPi : ∀ b ∈ M.A,
      Integrable (fun p => max (M.H (s p.1) b - M₀) 0 * M.f p.1 p.2 b) M.ν := by
    intro b hb
    have hgi : Integrable (fun p => M.H (s p.1) b * M.f p.1 p.2 b) M.ν := H.hsb.1.1.2 b hb
    refine Integrable.mono' (hgi.abs.add ((H.hdens b hb).1.const_mul |M₀|))
      ((((H.aemeas_H hb H.hsm).sub_const M₀).max aemeasurable_const).mul
        (H.hdens b hb).1.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [H.support hb] with p hp
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) hp.le), abs_mul,
      abs_of_pos hp]
    have hm : max (M.H (s p.1) b - M₀) 0 ≤ |M.H (s p.1) b| + |M₀| :=
      max_le (by linarith [le_abs_self (M.H (s p.1) b), neg_abs_le M₀]) (by positivity)
    have := mul_le_mul_of_nonneg_right hm hp.le
    linarith
  have hNi : ∀ b ∈ M.A,
      Integrable (fun p => max (-K - M.H (s p.1) b) 0 * M.f p.1 p.2 b) M.ν := by
    intro b hb
    have hgi : Integrable (fun p => M.H (s p.1) b * M.f p.1 p.2 b) M.ν := H.hsb.1.1.2 b hb
    refine Integrable.mono' (hgi.abs.add ((H.hdens b hb).1.const_mul K))
      ((((H.aemeas_H hb H.hsm).const_sub (-K)).max aemeasurable_const).mul
        (H.hdens b hb).1.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [H.support hb] with p hp
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) hp.le), abs_mul,
      abs_of_pos hp]
    have hm : max (-K - M.H (s p.1) b) 0 ≤ |M.H (s p.1) b| + K :=
      max_le (by linarith [neg_abs_le (M.H (s p.1) b)]) (by positivity)
    have := mul_le_mul_of_nonneg_right hm hp.le
    linarith
  have hdec : ∀ b ∈ M.A, M.agentEU (payoffOnly s) b +
      ∫ p, max (-K - M.H (s p.1) b) 0 * M.f p.1 p.2 b ∂M.ν =
      ∫ p, T b p * F b p ∂M.ν + ∫ p, max (M.H (s p.1) b - M₀) 0 * M.f p.1 p.2 b ∂M.ν := by
    intro b hb
    have hgi : Integrable (fun p => M.H (s p.1) b * M.f p.1 p.2 b) M.ν := H.hsb.1.1.2 b hb
    show ∫ p, M.H (s p.1) b * M.f p.1 p.2 b ∂M.ν + _ = _
    rw [← integral_add hgi (hNi b hb), ← integral_add (hTint b hb b hb) (hPi b hb)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hTdef, hF]
    have := hid (M.H (s p.1) b)
    linear_combination this * M.f p.1 p.2 b
  have hnn : ∀ b ∈ M.A, ∀ g : ℝ × Y → ℝ, (∀ p, 0 ≤ g p) →
      0 ≤ ∫ p, g p * M.f p.1 p.2 b ∂M.ν := by
    intro b hb g hg
    refine integral_nonneg_of_ae ?_
    filter_upwards [H.support hb] with p hp
    exact mul_nonneg (hg p) hp.le
  have hd0 := hdec b₀ hb₀
  have hP0 := hnn b₀ hb₀ (fun p => max (M.H (s p.1) b₀ - M₀) 0) (fun p => le_max_right _ _)
  filter_upwards [hevI, hevK] with b hbI hbK
  have hdb := hdec b hbK.2
  have hNb := hnn b hbK.2 (fun p => max (-K - M.H (s p.1) b) 0) (fun p => le_max_right _ _)
  have ht := hM₀ b hbK.2 ⟨by linarith [hbK.1.1], by linarith [hbK.1.2]⟩
  linarith

end AuxR1Setup

/-- Hypotheses that give `RouteE` and `RouteI`: a bounded payoff (reference), a local
likelihood-ratio bound, a bounded utility near `a` with an integrable principal, or a uniformly
integrable upper tail of the agent's utility with an integrable principal. -/
def RouteEIWitness (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  (∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) ∨ M.LocalLikelihoodRatioBound a ∨
    (M.UtilityBoundedNear s a ∧ M.PrincipalIntegrableNear s a) ∨
    (M.UtilityUpperTailUI s a ∧ M.PrincipalIntegrableNear s a)

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

omit H in
/-- `RouteI` from an integrable principal near `a` (immediate). -/
lemma lcu_routeI_of_principal (hP : M.PrincipalIntegrableNear s a) : auxR1RouteI M s a := by
  intro _ _
  obtain ⟨r, hr, hP⟩ := hP
  exact ⟨r, hr, fun b hb _ hbr => hP b hb hbr⟩

/-- `RouteE` from a bounded utility near `a`: the reference's proof (`routeE_of_bounded`, by
Scheffé's lemma) uses the bound on the payoff only to bound `H(s, ·)`. -/
lemma lcu_routeE_of_utility (hU : M.UtilityBoundedNear s a) : auxR1RouteE M s a := by
  obtain ⟨ρ, hρ, Cg, hgbd'⟩ := hU
  obtain ⟨ρ₀', hρ₀', hsub'⟩ := H.window
  set ρ₀ : ℝ := min ρ₀' ρ with hρ₀def
  have hρ₀ : 0 < ρ₀ := lt_min hρ₀' hρ
  have hsub : Icc (a - ρ₀) (a + ρ₀) ⊆ M.A := fun b hb =>
    hsub' ⟨by linarith [hb.1, min_le_left ρ₀' ρ], by linarith [hb.2, min_le_left ρ₀' ρ]⟩
  have hgbd : ∀ b ∈ Icc (a - ρ₀) (a + ρ₀), ∀ᵐ p ∂M.ν, |M.H (s p.1) b| ≤ Cg := fun b hb =>
    hgbd' b ⟨by linarith [hb.1, min_le_right ρ₀' ρ], by linarith [hb.2, min_le_right ρ₀' ρ]⟩
  refine ⟨ρ₀ / 2, by positivity, fun b₀ hb₀ _ hab => ?_⟩
  refine ContinuousWithinAt.upperSemicontinuousWithinAt ?_
  have hb₀K : b₀ ∈ Icc (a - ρ₀) (a + ρ₀) :=
    ⟨by linarith [(abs_lt.1 hab).1], by linarith [(abs_lt.1 hab).2]⟩
  have hevK : ∀ᶠ b in 𝓝[M.A] b₀, b ∈ Icc (a - ρ₀) (a + ρ₀) ∧ b ∈ M.A := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin
    exact Icc_mem_nhds (by linarith [(abs_lt.1 hab).1]) (by linarith [(abs_lt.1 hab).2])
  set g : ℝ → ℝ × Y → ℝ := fun b p => M.H (s p.1) b with hg
  set F : ℝ → ℝ × Y → ℝ := fun b p => M.f p.1 p.2 b with hF
  have hgm : ∀ b ∈ M.A, AEStronglyMeasurable (g b) M.ν := fun b hb =>
    (H.aemeas_H hb H.hsm).aestronglyMeasurable
  have hint : ∀ b ∈ Icc (a - ρ₀) (a + ρ₀), ∀ b' ∈ M.A,
      Integrable (fun p => g b p * F b' p) M.ν := by
    intro b hb b' hb'
    exact (H.hdens b' hb').1.bdd_mul (hgm b (hsub hb)) (c := Cg)
      ((hgbd b hb).mono fun p hp => by rwa [Real.norm_eq_abs])
  have key := aux_r1_moving_integral (μ := M.ν) (A := M.A) (b₀ := b₀) (C := Cg) (g := g)
    (F := F)
    (hevK.mono fun b hb => (H.hdens b hb.2).1) (H.hdens b₀ hb₀).1
    (hevK.mono fun b hb => (H.support hb.2).mono fun p hp => hp.le)
    (hevK.mono fun b hb => by simp only [hF]; rw [(H.hdens b hb.2).2, (H.hdens b₀ hb₀).2])
    (Eventually.of_forall fun p => ((H.hderiv b₀ hb₀).2 p.1 p.2).1.continuousWithinAt)
    (hevK.mono fun b hb => hint b hb.1 b hb.2) (hevK.mono fun b hb => hint b hb.1 b₀ hb₀)
    (hint b₀ hb₀K b₀ hb₀) (hevK.mono fun b hb => hgbd b hb.1) (hgbd b₀ hb₀K)
    (hevK.mono fun b hb => ((hgm b hb.2).sub (hgm b₀ hb₀)).mul
      (H.hdens b₀ hb₀).1.aestronglyMeasurable)
    (Eventually.of_forall fun p => (H.hH2 _ b₀ hb₀).1.continuousWithinAt)
  exact key

/-- `RouteE` and `RouteI` from any of the four witnesses. -/
lemma lcu_routeE_routeI (hW : M.RouteEIWitness s a) :
    auxR1RouteE M s a ∧ auxR1RouteI M s a := by
  rcases hW with ⟨X, hX⟩ | hL | ⟨hU, hP⟩ | ⟨hTl, hP⟩
  · exact ⟨H.routeE_of_bounded hX, H.routeI_of_bounded hX⟩
  · exact ⟨H.lcu_routeE hL, H.lcu_routeI hL⟩
  · exact ⟨H.lcu_routeE_of_utility hU, lcu_routeI_of_principal hP⟩
  · exact ⟨H.lcu_routeE_of_upperTail hTl, lcu_routeI_of_principal hP⟩

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979

namespace HolmstromProofs.H79R1CliffModel

open Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y] {M : GeneralSignalModel Y}

/-- The cliff model has a bounded utility near any interior action `a > 1`, at any contract
paying at least `0`, **whatever the payoff**: for `b ∈ [a − ρ, a + ρ]` and `w ≥ 0`,
`−1 − exp(a + ρ) ≤ H(w, b) ≤ 2`. -/
lemma clModel_utilityBoundedNear (hH : M.H = clH) {s : ℝ → ℝ} {a : ℝ}
    (ha : 1 < a) (hs : ∀ᵐ p ∂M.ν, 0 ≤ s p.1) : M.UtilityBoundedNear s a := by
  set ρ : ℝ := (a - 1) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  refine ⟨ρ, hρ0, 3 + Real.exp (a + ρ), fun b hb => ?_⟩
  have hb1 : 1 < b := by linarith [hb.1]
  have hbpos : 0 < b := by linarith
  filter_upwards [hs] with p hp
  rw [hH]
  unfold clH
  set w := s p.1
  have e1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e2 := Real.exp_pos (-w)
  have e3 : Real.exp (b * (1 - w)) ≤ Real.exp (a + ρ) :=
    Real.exp_le_exp.2 (by nlinarith [hb.2])
  have e4 := Real.exp_pos (b * (1 - w))
  have hup : -2 ≤ (Real.exp (b * (1 - w)) - 2) / b := by
    rw [le_div_iff₀ hbpos]; nlinarith
  have hlo : (Real.exp (b * (1 - w)) - 2) / b ≤ Real.exp (a + ρ) := by
    rw [div_le_iff₀ hbpos]
    have := Real.exp_pos (a + ρ)
    nlinarith
  rw [abs_le]
  constructor <;> linarith

end HolmstromProofs.H79R1CliffModel
