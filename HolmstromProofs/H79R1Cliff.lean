/-
`H79-R1` — the case "cliff at or below the minimum pay `c`" of `gap_farActions`.

Mathematical notes: `notas/H79R1-gap-farActions.md`, sections 6–8.

The reference's proof of R1 uses `auxR1RouteF` only in `far_excluded`, to bound
`|∂H/∂w (w, b)|` for `w ∈ [c, d + K + 1]` and far actions `b ≥ a + ρ`. On the good set of the
perturbation, the perturbed pay stays in `[c + 1/(2K), d + K + 1]`
(`s ≥ c + 1/K` there and `|σ_t − s| ≤ 1/(2K)`), so the bound is needed only **above `c`**:

* `lcRouteFAbove` — `RouteF` restricted to the wealth levels `w ≥ c + γ`, for every `γ > 0`.
* `lc_pert_diff_bound`, `lc_delta_abs_le`, `lc_far_excluded` — copies of the reference's
  `pert_diff_bound`, `delta_abs_le`, `far_excluded` that need only `lcRouteFAbove`.
* `lc_best_response`, `lc_dominates_caseA`, `lc_dominates_caseC` — **verbatim copies** of the
  reference's `best_response`, `dominates_caseA`, `dominates_caseC` (in
  `NonseparableBestResponse.lean` and `NonseparableDomination.lean`), with the hypothesis
  `hRF : auxR1RouteF M a` replaced by `hfar : lcFarExcl M s a η`, the conclusion of
  `far_excluded`. This is **flagged duplication**: the reference's lemmas take `hRF` as an
  explicit argument, so they cannot be reused with a weaker hypothesis.
* `lc_dominates_of_routeFAbove` — R1 from `RouteE`, `lcRouteFAbove`, `RouteI`.
* `routeFAbove_of_cliff` — `lcRouteFAbove` follows from `CliffAtOrBelowMinPay`: at every wealth
  `w > c`, the agent's utility is bounded below over the actions `b ≥ a`.
* `of_boundedPayoff_of_cliff` — R1 with a bounded payoff and `CliffAtOrBelowMinPay`.

The declarations with the `lc` prefix live in the reference's namespace
`Papers.Holmstrom1979.GeneralSignalModel(.AuxR1Setup)` so that the copied proofs can keep the
reference's dot notation (`H.window`, `H.ell_near`, …). No reference file is edited.
-/
import HolmstromProofs.Concave
import Papers.Holmstrom1979.NonseparableBoundedRegime

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- `RouteF` restricted to the wealth levels at least `γ` above the minimum pay `c`. -/
def lcRouteFAbove (M : GeneralSignalModel Y) (a : ℝ) : Prop :=
  ∀ m γ ρ : ℝ, 0 < γ → 0 < ρ → ∃ L, ∀ w ∈ Icc (M.c + γ) m, ∀ b ∈ M.A, a + ρ ≤ b →
    |deriv (fun w => M.H w b) w| ≤ L

/-- The conclusion of the reference's `far_excluded` for a fixed perturbation direction `η`:
for small `t`, no action at distance `≥ ρ` from `a` beats `a` under the perturbed contract. -/
def lcFarExcl (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (η : ℝ × Y → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ t₁ > 0, ∀ t, |t| ≤ t₁ → ∀ b ∈ M.A, ρ ≤ |b - a| →
    M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b <
      M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a

/-- One-sided version of `lcFarExcl`: only `0 ≤ t ≤ t₁`. The dominance arguments
(`lc_dominates_caseA'`, `lc_dominates_caseC'`) only perturb with `t > 0`, and a direction that
only **lowers** the pay on some states (`η ≤ 0` there) controls the far actions only for `t ≥ 0`. -/
def lcFarExclPos (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (η : ℝ × Y → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ t₁ > 0, ∀ t, 0 ≤ t → t ≤ t₁ → ∀ b ∈ M.A, ρ ≤ |b - a| →
    M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b <
      M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a

/-- The two-sided exclusion gives the one-sided one. -/
lemma lcFarExcl.toPos {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {η : ℝ × Y → ℝ}
    (h : lcFarExcl M s a η) : lcFarExclPos M s a η := by
  intro ρ hρ
  obtain ⟨t₁, ht₁, h⟩ := h ρ hρ
  exact ⟨t₁, ht₁, fun t ht0 ht => h t (by rw [abs_of_nonneg ht0]; exact ht)⟩

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- `pert_diff_bound` with the derivative bound asked only on `[c + 1/(2K), d + K + 1]`. -/
lemma lc_pert_diff_bound {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {b : ℝ} (hb : b ∈ M.A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹ / 2) (M.d + ((n : ℝ) + 1) + 1),
      |deriv (fun w => M.H w b) w| ≤ L) :
    ∀ᵐ p ∂M.ν, |M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b -
      M.H (s p.1) b| ≤ L * (((n : ℝ) + 1) * (|t| * C)) := by
  filter_upwards [H.pert_ae hC hn ht, hC, hn] with p hp hCp hnp
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hsI := good_s_mem hpg
    have hcs : M.c + ((n : ℝ) + 1)⁻¹ ≤ s p.1 := hpg.1.2.1
    have hr : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    have hr0 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hd := hp.2.2.2.1
    have hσI : SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ∈
        Icc (M.c + ((n : ℝ) + 1)⁻¹ / 2) (M.d + ((n : ℝ) + 1) + 1) := by
      rw [abs_le] at hd
      exact ⟨by linarith [hd.1], by linarith [hsI.2, hd.2]⟩
    have hsI' : s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹ / 2) (M.d + ((n : ℝ) + 1) + 1) :=
      ⟨by linarith, by linarith [hsI.2]⟩
    refine (aux_r1_mvt (H.hconc b hb).1 hL hsI' hσI).trans ?_
    refine mul_le_mul_of_nonneg_left (hp.2.2.1.trans ?_) hL0
    gcongr
  · rw [hp.2.2.2.2.1 hpg, sub_self, abs_zero]
    have hC0' : 0 ≤ C := (abs_nonneg _).trans hCp
    positivity

/-- `delta_abs_le` with the derivative bound asked only on `[c + 1/(2K), d + K + 1]`. -/
lemma lc_delta_abs_le {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {b : ℝ} (hb : b ∈ M.A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹ / 2) (M.d + ((n : ℝ) + 1) + 1),
      |deriv (fun w => M.H w b) w| ≤ L) :
    |M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
      M.agentEU (payoffOnly s) b| ≤ L * (((n : ℝ) + 1) * (|t| * C)) := by
  rw [H.agentEU_sub (H.pert_inClass hηm hC hn ht) hb]
  have hbound : ∀ᵐ p ∂M.ν, ‖(M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) b -
      M.H (s p.1) b) * M.f p.1 p.2 b‖ ≤ L * (((n : ℝ) + 1) * (|t| * C)) * M.f p.1 p.2 b := by
    filter_upwards [H.lc_pert_diff_bound hC hn ht hb hL0 hL, H.support hb] with p hp hfp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfp]
    exact mul_le_mul_of_nonneg_right hp hfp.le
  have := norm_integral_le_of_norm_le ((H.hdens b hb).1.const_mul _) hbound
  rwa [integral_const_mul, (H.hdens b hb).2, mul_one, Real.norm_eq_abs] at this

/-- `far_excluded` from `lcRouteFAbove` instead of `auxR1RouteF`. -/
lemma lc_far_excluded (hRF : lcRouteFAbove M a) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t₁ > 0, ∀ t, |t| ≤ t₁ → ∀ b ∈ M.A, ρ ≤ |b - a| →
      M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b <
        M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a := by
  obtain ⟨L, hL⟩ := hRF (|M.c - 1| + |M.d + ((n : ℝ) + 1) + 1|) (((n : ℝ) + 1)⁻¹ / 2) ρ
    (by positivity) hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + L' * K * C + C + 1 with hQ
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
    have hLKC : 0 ≤ L' * K * C := by positivity
    have h2 : (|C'| + C) * |t| ≤ Q * |t| := mul_le_mul_of_nonneg_right (by linarith) hta
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · have hab' : a + ρ ≤ b := by
      rw [abs_of_nonneg (by linarith)] at hab; linarith
    have hLb : ∀ w ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹ / 2) (M.d + ((n : ℝ) + 1) + 1),
        |deriv (fun w => M.H w b) w| ≤ L' := by
      intro w hw
      refine (hL w ⟨hw.1, ?_⟩ b hb hab').trans (le_max_left _ _)
      have := le_abs_self (M.d + K + 1)
      linarith [hw.2, abs_nonneg (M.c - 1)]
    have := H.lc_delta_abs_le hηm hC hn ht1 hb hL'0 hLb
    have h3 := (le_abs_self _).trans this
    have h4 : L' * (K * (|t| * C)) + C * |t| ≤ Q * |t| := by
      have : L' * (K * (|t| * C)) = L' * K * C * |t| := by ring
      rw [this]; nlinarith [abs_nonneg C']
    linarith

/-! ### Verbatim copies of the reference, with `hRF` replaced by `hfar` (flagged duplication) -/

-- Copy of `best_response` (`NonseparableBestResponse.lean`), `hRF` replaced by `hfar`, and
-- only for `0 ≤ t` (one-sided exclusion `lcFarExclPos`).
lemma lc_best_response (hRE : auxR1RouteE M s a) {η : ℝ × Y → ℝ}
    (hfar : lcFarExclPos M s a η) {C : ℝ}
    {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) :
    ∃ ρw > 0, ∀ ρ, 0 < ρ → ρ ≤ ρw → ∃ t₁ > 0, ∀ t, 0 ≤ t → t ≤ t₁ →
      ∃ a' ∈ Icc (a - ρ) (a + ρ), Rubinstein.Lecture03.IsArgmax
        (M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t)) M.A a' := by
  obtain ⟨rE, hrE, hE⟩ := hRE
  obtain ⟨ρ₀, hρ₀, hsub₀⟩ := H.window
  refine ⟨min (rE / 2) (ρ₀ / 2), by positivity, fun ρ hρ hρw => ?_⟩
  have hρ1 : ρ ≤ rE / 2 := hρw.trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₀ / 2 := hρw.trans (min_le_right _ _)
  have hsub2 : Icc (a - 2 * ρ) (a + 2 * ρ) ⊆ M.A := fun b hb =>
    hsub₀ ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hsub1 : Icc (a - ρ) (a + ρ) ⊆ M.A := fun b hb =>
    hsub2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
  obtain ⟨t₁, ht₁, hfar⟩ := hfar ρ hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  refine ⟨min t₁ (K⁻¹ ^ 2 / 2 / (C + 1)), by positivity, fun t ht0 ht => ?_⟩
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans (min_le_right _ _)
    rw [abs_of_nonneg ht0]
    rwa [le_div_iff₀ (by linarith)] at this
  refine aux_r1_exists_argmax hρ.le hsub1 (fun b hb => ?_)
    (fun b hb hab => hfar t ht0 (ht.trans (min_le_left _ _)) b hb hab.le)
  have hΔ := H.delta_cont hηm hC hn ht1 hsub2 hb hρ
  have hW : UpperSemicontinuousWithinAt (M.agentEU (payoffOnly s)) M.A b := by
    by_cases hba : b = a
    · rw [hba]; exact H.agentEU_cont_a.upperSemicontinuousWithinAt
    · refine hE b (hsub1 hb) (abs_pos.2 (sub_ne_zero.2 hba)) ?_
      have : |b - a| ≤ ρ := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
      linarith
  have := hW.add hΔ.upperSemicontinuousWithinAt
  simpa using this

-- Copy of `dominates_caseA` (`NonseparableDomination.lean`), `hRF` replaced by `hfar`
-- (one-sided: only `t > 0` is used).
lemma lc_dominates_caseA' (hRE : auxR1RouteE M s a)
    (hRI : auxR1RouteI M s a) {η : ℝ × Y → ℝ} (hfar : lcFarExclPos M s a η) {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 0)
    (h3 : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set mrs := fun x => SignalModel.auxGenMrs (M.auxR1Shadow a) s x with hmrs
  set ψ : ℝ × Y → ℝ := fun p => mrs p.1 * η p with hψ
  have hψm : AEStronglyMeasurable ψ M.ν := (H.aemeas_mrs.aestronglyMeasurable).mul hηm
  have hψC : ∀ᵐ p ∂M.ν, |ψ p| ≤ K * C := by
    filter_upwards [hC, hn] with p hCp hnp
    simp only [hψ, abs_mul]
    by_cases hpg : p ∈ auxR1Good M s a D n
    · exact mul_le_mul hpg.1.2.2.2.2.1 hCp (abs_nonneg _) hKpos.le
    · rw [hnp hpg, abs_zero, mul_zero]; positivity
  have hψn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → ψ p = 0 := by
    filter_upwards [hn] with p hnp hpg
    simp only [hψ, hnp hpg, mul_zero]
  set L₃ : ℝ := ∫ p, ψ p * M.f p.1 p.2 a ∂M.ν with hL₃
  have hL₃neg : L₃ < 0 := h3
  set R : ℝ := ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν with hR
  obtain ⟨k, hk, rq, hrq, hq⟩ := H.hquad
  set θ : ℝ := min 1 (-L₃ / (4 * (|R| + 1))) with hθ
  have hθpos : 0 < θ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hθR : (|R| + 1) * θ ≤ -L₃ / 4 := by
    have := min_le_right 1 (-L₃ / (4 * (|R| + 1)))
    rw [← hθ] at this
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|R| + 1))] at this
    nlinarith [abs_nonneg R]
  set ε : ℝ := k * θ ^ 2 / (2 * (1 + θ)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨t₀, ht₀, ρN, hρN, hNE⟩ := H.near_expansion hηm hC0 hC hn hεpos
  obtain ⟨rI, hrI, hInt⟩ := H.integrable_near hRI
  obtain ⟨r₃, hr₃, hell⟩ := H.ell_near hψm (by positivity) hψC hψn (ε := -L₃ / 4) (by linarith)
  obtain ⟨rP, hrP, hPr⟩ := H.principal_rate' one_pos
  obtain ⟨ρw, hρw, hBR⟩ := H.lc_best_response hRE hfar hηm hC0 hC hn
  set ρ : ℝ := min (min (min ρN rq) (min (rI / 2) r₃)) (min (rP / 2) ρw) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρN' : ρ ≤ ρN := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρq : ρ ≤ rq := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρI : ρ ≤ rI / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ r₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρP : ρ ≤ rP / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρw' : ρ ≤ ρw := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t₁, ht₁, hBRt⟩ := hBR ρ hρpos hρw'
  have hPP := H.pert_principal hηm hC0 hC hn (ε := -L₃ / 4) (by linarith)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) *
          M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
          M.principalEU (payoffOnly s) b +
          t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤
            -L₃ / 4 * |t|) ∧
        t < t₀ ∧ t < t₁ ∧ t < K⁻¹ ^ 2 / 2 / (C + 1)) ∧ t ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact hPP.and ((eventually_lt_nhds ht₀).and ((eventually_lt_nhds ht₁).and
      (eventually_lt_nhds (by positivity))))
  obtain ⟨t, ⟨hPt, htt₀, htt₁, htK⟩, htpos⟩ := hev.exists
  have ht : 0 < t := htpos
  have hta : |t| = t := abs_of_pos ht
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    rw [hta]; rw [lt_div_iff₀ (by linarith)] at htK; exact htK.le
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσdef
  obtain ⟨a', ha'I, hmax⟩ := hBRt t ht.le htt₁.le
  have ha'A : a' ∈ M.A := hmax.1
  have he : |a' - a| ≤ ρ := abs_le.2 ⟨by linarith [ha'I.1], by linarith [ha'I.2]⟩
  have hW := H.pert_agentEU_a hηm hC hn ht1
  -- location
  have hloc : |a' - a| ≤ θ * t := by
    have hq' := hq a' ha'A (he.trans hρq)
    have hN := hNE t (by rw [hta]; exact htt₀.le) a' ha'A (he.trans hρN')
    rw [h2, mul_zero, sub_zero] at hN
    have hge : M.agentEU σ a ≤ M.agentEU σ a' := hmax.2 a H.haA
    have hN' := (le_abs_self _).trans hN
    rw [hta] at hN'
    have hsq : (a' - a) ^ 2 = |a' - a| ^ 2 := (sq_abs _).symm
    rw [hsq] at hq'
    refine aux_r1_location hk hθpos ht ?_
    rw [← hε]
    nlinarith
  have hlocρ : |a' - a| < rI := by linarith [he, hρI]
  have hGs := hInt a' ha'A hlocρ
  obtain ⟨hint', hPa'⟩ := hPt a' ha'A hGs
  refine ⟨σ, a', H.pert_inClass hηm hC hn ht1, hint', hmax, ?_, ?_⟩
  · -- the principal
    have hrate := hPr a' ha'A (by linarith [he, hρP])
    have hl3 := hell a' ha'A (he.trans hρ3)
    rw [hta] at hPa'
    have hP1 : M.principalEU (payoffOnly s) a - (|R| + 1) * |a' - a| ≤
        M.principalEU (payoffOnly s) a' := by
      have i1 := neg_abs_le (M.principalEU (payoffOnly s) a' - M.principalEU (payoffOnly s) a -
        R * (a' - a))
      have i2 : -(|R| * |a' - a|) ≤ R * (a' - a) := by
        have := neg_abs_le (R * (a' - a)); rw [abs_mul] at this; exact this
      linarith
    have hP2 : (|R| + 1) * |a' - a| ≤ (|R| + 1) * (θ * t) :=
      mul_le_mul_of_nonneg_left hloc (by positivity)
    have hl3' : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν ≤
        L₃ + -L₃ / 4 := by
      have := le_abs_self ((∫ p, ψ p * M.f p.1 p.2 a' ∂M.ν) - L₃)
      change (∫ p, ψ p * M.f p.1 p.2 a' ∂M.ν) ≤ _
      linarith
    have hm1 := neg_abs_le (M.principalEU σ a' - M.principalEU (payoffOnly s) a' +
      t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν)
    have hm2 : t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
        M.f p.1 p.2 a' ∂M.ν ≤ t * (L₃ + -L₃ / 4) := mul_le_mul_of_nonneg_left hl3' ht.le
    have hθt : (|R| + 1) * (θ * t) ≤ -L₃ / 4 * t := by
      have := mul_le_mul_of_nonneg_right hθR ht.le; linarith
    have A1 : M.principalEU (payoffOnly s) a' - t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a)
        s p.1 * η p * M.f p.1 p.2 a' ∂M.ν - -L₃ / 4 * t ≤ M.principalEU σ a' := by
      linarith [hm1, hPa']
    have A3 : -L₃ / 4 * t = -(1 / 4) * (t * L₃) := by ring
    have A2' : t * (L₃ + -L₃ / 4) = 3 / 4 * (t * L₃) := by ring
    have A5 : t * L₃ < 0 := mul_neg_of_pos_of_neg ht hL₃neg
    rw [A3] at A1 hθt
    rw [A2'] at hm2
    linarith
  · -- the agent
    have hge : M.agentEU σ a ≤ M.agentEU σ a' := hmax.2 a H.haA
    rw [hW] at hge
    have := mul_pos ht h1
    linarith

-- Copy of `dominates_caseC` (`NonseparableDomination.lean`), `hRF` replaced by `hfar`
-- (one-sided: only `t > 0` is used).
lemma lc_dominates_caseC' (hRE : auxR1RouteE M s a)
    (hRI : auxR1RouteI M s a) {α : ℝ}
    (hα : ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α)
    {η : ℝ × Y → ℝ} (hfar : lcFarExclPos M s a η) {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨hαpos, hRpos⟩ := H.R_pos hα
  set R : ℝ := ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν with hR
  obtain ⟨k, hk, rq, hrq, hq⟩ := H.hquad
  obtain ⟨Kq, hKq, rql, hrql, hql⟩ := H.hquadlb
  set Fη : ℝ := ∫ p, η p * M.fa p.1 p.2 a ∂M.ν with hFη
  set B₁ : ℝ := 1 + 3 / k with hB₁
  have hB₁pos : 0 < B₁ := by positivity
  set ε : ℝ := min (1 / (4 * (4 * Kq + 1))) (min 1 (1 / (16 * Kq * (2 + 3 / k)))) with hε
  have hεpos : 0 < ε := by positivity
  have hεA : ε ≤ 1 / (4 * (4 * Kq + 1)) := min_le_left _ _
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεB : ε * (2 + 3 / k) ≤ 1 / (16 * Kq) := by
    have h : ε ≤ 1 / (16 * Kq * (2 + 3 / k)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 2 + 3 / k := by positivity
    calc ε * (2 + 3 / k) ≤ 1 / (16 * Kq * (2 + 3 / k)) * (2 + 3 / k) :=
          mul_le_mul_of_nonneg_right h hpos.le
      _ = 1 / (16 * Kq) := by field_simp
  obtain ⟨t₀, ht₀, ρN, hρN, hNE⟩ := H.near_expansion hηm hC0 hC hn hεpos
  obtain ⟨rI, hrI, hInt⟩ := H.integrable_near hRI
  obtain ⟨rP, hrP, hPr⟩ := H.principal_rate' (c := R / 2) (by linarith)
  obtain ⟨ρw, hρw, hBR⟩ := H.lc_best_response hRE hfar hηm hC0 hC hn
  obtain ⟨ρ₀, hρ₀, hsub₀⟩ := H.window
  set ρ : ℝ := min (min (min ρN rq) (min (rI / 2) (rP / 2))) (min ρw (min 1 (K⁻¹ / 2))) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρN' : ρ ≤ ρN := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρq : ρ ≤ rq := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρI : ρ ≤ rI / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρP : ρ ≤ rP / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρw' : ρ ≤ ρw := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρK : ρ ≤ K⁻¹ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨t₁, ht₁, hBRt⟩ := hBR ρ hρpos hρw'
  set Q : ℝ := α * (|Fη| + K * C) * B₁ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set εP : ℝ := R / (64 * Kq) with hεP
  have hεPpos : 0 < εP := by positivity
  have hPP := H.pert_principal hηm hC0 hC hn hεPpos
  set hm : ℝ := min (min ρN rql) ρ₀ with hhm
  have hmpos : 0 < hm := by positivity
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) *
          M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
          M.principalEU (payoffOnly s) b +
          t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤
            εP * |t|) ∧
        t < t₀ ∧ t < t₁ ∧ t < K⁻¹ ^ 2 / 2 / (C + 1) ∧ t < 4 * Kq * hm ∧ t * (Q + 1) < εP) ∧
        t ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hc : Tendsto (fun t : ℝ => t * (Q + 1)) (𝓝 0) (𝓝 (0 * (Q + 1))) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at hc
    exact hPP.and ((eventually_lt_nhds ht₀).and ((eventually_lt_nhds ht₁).and
      ((eventually_lt_nhds (by positivity)).and ((eventually_lt_nhds (by positivity)).and
        (hc.eventually (eventually_lt_nhds hεPpos))))))
  obtain ⟨t, ⟨hPt, htt₀, htt₁, htK, hth, htQ⟩, htpos⟩ := hev.exists
  have ht : 0 < t := htpos
  have hta : |t| = t := abs_of_pos ht
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    rw [hta]; rw [lt_div_iff₀ (by linarith)] at htK; exact htK.le
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσdef
  obtain ⟨a', ha'I, hmax⟩ := hBRt t ht.le htt₁.le
  have ha'A : a' ∈ M.A := hmax.1
  have he : |a' - a| ≤ ρ := abs_le.2 ⟨by linarith [ha'I.1], by linarith [ha'I.2]⟩
  have hW := H.pert_agentEU_a hηm hC hn ht1
  have hΔa : M.agentEU σ a - M.agentEU (payoffOnly s) a = 0 := by rw [hW, h1]; ring
  -- the test point
  set h : ℝ := t / (4 * Kq) with hh
  have hhpos : 0 < h := by positivity
  have hhm : h < hm := by rw [hh, div_lt_iff₀ (by positivity)]; linarith
  have hhN : h ≤ ρN := hhm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhq : h ≤ rql := hhm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh0 : h ≤ ρ₀ := hhm.le.trans (min_le_right _ _)
  have hb₁A : a + h ∈ M.A := hsub₀ ⟨by linarith, by linarith⟩
  have hah : |a + h - a| = h := by rw [add_sub_cancel_left, abs_of_pos hhpos]
  have hN1 := hNE t (by rw [hta]; exact htt₀.le) (a + h) hb₁A (by rw [hah]; exact hhN)
  rw [hΔa, h2, hah, hta, add_sub_cancel_left, mul_one, sub_zero] at hN1
  have hql' := hql (a + h) hb₁A (by rw [hah]; exact hhq)
  rw [add_sub_cancel_left] at hql'
  have hbump := aux_r1_caseC_bump hKq ht hh hεA hql' hN1
  have hge : M.agentEU σ (a + h) ≤ M.agentEU σ a' := hmax.2 (a + h) hb₁A
  have hagent : M.agentEU (payoffOnly s) a + t ^ 2 / (8 * Kq) ≤ M.agentEU σ a' := by linarith
  -- location
  have hN2 := hNE t (by rw [hta]; exact htt₀.le) a' ha'A (he.trans hρN')
  rw [hΔa, h2, hta, mul_one, sub_zero] at hN2
  have hq' := hq a' ha'A (he.trans hρq)
  have hstar : t ^ 2 / (8 * Kq) ≤ -k * (a' - a) ^ 2 + t * (a' - a) + ε * t ^ 2 +
      ε * t * |a' - a| := by
    have i1 := le_abs_self (M.agentEU σ a' - M.agentEU (payoffOnly s) a' - t * (a' - a))
    have e1 : ε * t * (t + |a' - a|) = ε * t ^ 2 + ε * t * |a' - a| := by ring
    rw [e1] at hN2
    have e2 : -k * (a' - a) ^ 2 + t * (a' - a) + ε * t ^ 2 + ε * t * |a' - a| =
        -(k * (a' - a) ^ 2) + t * (a' - a) + (ε * t ^ 2 + ε * t * |a' - a|) := by ring
    rw [e2]
    linarith
  obtain ⟨hlo, hup⟩ := aux_r1_caseC_loc hk hKq ht hεpos.le hε1 hεB hstar
  have he'pos : 0 < a' - a := lt_of_lt_of_le (by positivity) hlo
  -- the principal
  have hGs := hInt a' ha'A (by linarith [he, hρI])
  obtain ⟨hint', hPa'⟩ := hPt a' ha'A hGs
  rw [hta] at hPa'
  have hmrs : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν =
      α * ∫ p, η p * M.f p.1 p.2 a' ∂M.ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hα] with p hp
    rw [hp]; ring
  have hphi := H.phi_taylor hηm hC0 hC hn ha'A (by
    have : 0 < K⁻¹ := inv_pos.2 hKpos
    linarith [he, hρK])
  rw [h1, sub_zero] at hphi
  have he1 : |a' - a| ≤ 1 := he.trans hρ1
  have hphi' : |∫ p, η p * M.f p.1 p.2 a' ∂M.ν| ≤ (|Fη| + K * C) * |a' - a| :=
    aux_r1_taylor_abs (by positivity) he1 hphi
  have hsmall : |t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
      M.f p.1 p.2 a' ∂M.ν| ≤ Q * t ^ 2 := by
    rw [hmrs, abs_mul, abs_mul, hta, abs_of_pos hαpos]
    have i1 : (|Fη| + K * C) * |a' - a| ≤ (|Fη| + K * C) * (B₁ * t) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    have i2 : α * |∫ p, η p * M.f p.1 p.2 a' ∂M.ν| ≤ α * ((|Fη| + K * C) * (B₁ * t)) :=
      mul_le_mul_of_nonneg_left (hphi'.trans i1) hαpos.le
    have e : t * (α * ((|Fη| + K * C) * (B₁ * t))) = Q * t ^ 2 := by rw [hQ]; ring
    calc t * (α * |∫ p, η p * M.f p.1 p.2 a' ∂M.ν|) ≤ t * (α * ((|Fη| + K * C) * (B₁ * t))) :=
          mul_le_mul_of_nonneg_left i2 ht.le
      _ = Q * t ^ 2 := e
  have hrate := hPr a' ha'A (by linarith [he, hρP])
  rw [abs_of_pos he'pos] at hrate
  refine ⟨σ, a', H.pert_inClass hηm hC hn ht1, hint', hmax, ?_, ?_⟩
  · have r1 := neg_abs_le (M.principalEU (payoffOnly s) a' - M.principalEU (payoffOnly s) a -
      R * (a' - a))
    have r2 := neg_abs_le (M.principalEU σ a' - M.principalEU (payoffOnly s) a' +
      t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν)
    have r3 := le_abs_self (t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
      M.f p.1 p.2 a' ∂M.ν)
    have r4 : R / 2 * (t / (16 * Kq)) ≤ R / 2 * (a' - a) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have r5 : R / 2 * (t / (16 * Kq)) = 2 * (εP * t) := by rw [hεP]; field_simp; ring
    have r6a : Q * t < εP := by
      have e : t * (Q + 1) = Q * t + t := by ring
      linarith
    have r6 : Q * t ^ 2 < εP * t := by
      calc Q * t ^ 2 = (Q * t) * t := by ring
        _ < εP * t := mul_lt_mul_of_pos_right r6a ht
    have r7 : R * (a' - a) - R / 2 * (a' - a) = R / 2 * (a' - a) := by ring
    linarith
  · have : 0 < t ^ 2 / (8 * Kq) := by positivity
    linarith

/-- `lc_dominates_caseA'` from the two-sided exclusion `lcFarExcl`. -/
lemma lc_dominates_caseA (hRE : auxR1RouteE M s a)
    (hRI : auxR1RouteI M s a) {η : ℝ × Y → ℝ} (hfar : lcFarExcl M s a η) {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 0)
    (h3 : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  H.lc_dominates_caseA' hRE hRI hfar.toPos hηm hC0 hC hn h1 h2 h3

/-- `lc_dominates_caseC'` from the two-sided exclusion `lcFarExcl`. -/
lemma lc_dominates_caseC (hRE : auxR1RouteE M s a)
    (hRI : auxR1RouteI M s a) {α : ℝ}
    (hα : ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α)
    {η : ℝ × Y → ℝ} (hfar : lcFarExcl M s a η) {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  H.lc_dominates_caseC' hRE hRI hα hfar.toPos hηm hC0 hC hn h1 h2

end AuxR1Setup

/-- R1 from `RouteE`, `lcRouteFAbove` and `RouteI`: the reference's
`aux_r1_dominates_of_routeFacts` with `RouteF` weakened to `lcRouteFAbove`. -/
lemma lc_dominates_of_routeFAbove (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hRE : M.auxR1RouteE s a) (hRF : M.lcRouteFAbove a) (hRI : M.auxR1RouteI s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  rcases H.trichotomy with ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ |
      ⟨⟨α, hα⟩, η, C, n, hm, hC0, hC, hn, h1, h2⟩
  · exact H.lc_dominates_caseA hRE hRI (fun ρ hρ => H.lc_far_excluded hRF hm hC0 hC hn hρ)
      hm hC0 hC hn h1 h2 h3
  · exact H.lc_dominates_caseC hRE hRI hα (fun ρ hρ => H.lc_far_excluded hRF hm hC0 hC hn hρ)
      hm hC0 hC hn h1 h2

end GeneralSignalModel

end Papers.Holmstrom1979

namespace HolmstromProofs.H79R1

open Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

/-- **Cliff at or below the minimum pay.** At every wealth strictly above the minimum pay `c`,
the agent's utility is bounded below over the actions `b ≥ a`. Equivalently, the limit
`H_∞(w) = lim_{b → sup A} H(w, b)` is finite for every `w > c`. -/
def CliffAtOrBelowMinPay (a : ℝ) : Prop :=
  ∀ w : ℝ, M.c < w → ∃ B : ℝ, ∀ b ∈ M.A, a ≤ b → B ≤ M.H w b

/-- `CliffAtOrBelowMinPay` implies `lcRouteFAbove`. On `[c + γ/2, hi]` the utility at the
actions `b ≥ a` lies between the two endpoint bounds (concavity) and `H(·, a)` (monotonicity in
the action); the derivative is then squeezed by the tangent-line inequality. -/
lemma routeFAbove_of_cliff (hconc : M.AgentRiskAverse) (hH2 : M.MarginalDisutilityPos)
    (hA : IsPreconnected M.A) {a : ℝ} (ha : a ∈ M.A) (hcl : CliffAtOrBelowMinPay M a) :
    M.lcRouteFAbove a := by
  intro m γ ρ hγ hρ
  have hc := le_abs_self M.c
  have hm0 := abs_nonneg m
  have hc0 := abs_nonneg M.c
  have hmm := le_abs_self m
  obtain ⟨B₁, hB₁⟩ := hcl (M.c + γ / 2) (by linarith)
  obtain ⟨B₂, hB₂⟩ := hcl (|m| + |M.c| + γ + 1) (by linarith)
  obtain ⟨T, hT⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hconc a ha).1.continuous.continuousOn (s := Icc (M.c + γ / 2) (|m| + |M.c| + γ + 1)))
  have hanti := M.aux_r1_strictAntiOn hA hH2
  set B := min B₁ B₂ with hB
  refine ⟨(T - B) * (1 + 2 / γ), fun w hw b hb hab => ?_⟩
  have hab' : a ≤ b := by linarith
  have hlow : ∀ v ∈ Icc (M.c + γ / 2) (|m| + |M.c| + γ + 1), B ≤ M.H v b := by
    intro v hv
    have h := (M.aux_r1_concaveOn hconc hb).min_le_of_mem_Icc (mem_univ _) (mem_univ _) hv
    exact (min_le_min (hB₁ b hb hab') (hB₂ b hb hab')).trans h
  have hup : ∀ v ∈ Icc (M.c + γ / 2) (|m| + |M.c| + γ + 1), M.H v b ≤ T := by
    intro v hv
    have h1 : M.H v b ≤ M.H v a := (hanti v).antitoneOn ha hb hab'
    have h2 := hT v hv
    simp only [Real.norm_eq_abs] at h2
    linarith [le_abs_self (M.H v a)]
  have hw0 : w ∈ Icc (M.c + γ / 2) (|m| + |M.c| + γ + 1) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hwp : w + 1 ∈ Icc (M.c + γ / 2) (|m| + |M.c| + γ + 1) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hwm : w + -(γ / 2) ∈ Icc (M.c + γ / 2) (|m| + |M.c| + γ + 1) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨d1, d2, d3⟩ := hconc b hb
  have tp : M.H (w + 1) b ≤ M.H w b + 1 * deriv (fun w => M.H w b) w :=
    tangent_le d1 d2 d3 w 1
  have tm : M.H (w + -(γ / 2)) b ≤ M.H w b + -(γ / 2) * deriv (fun w => M.H w b) w :=
    tangent_le d1 d2 d3 w (-(γ / 2))
  have a1 := hlow w hw0
  have a2 := hup w hw0
  have a3 := hlow (w + 1) hwp
  have a5 := hup (w + -(γ / 2)) hwm
  have a6 := hlow (w + -(γ / 2)) hwm
  set Dw := deriv (fun w => M.H w b) w with hDw
  have hTB : 0 ≤ T - B := by linarith
  have hg : 0 < 2 / γ := by positivity
  have key : γ / 2 * Dw ≤ T - B := by
    have e : -(γ / 2) * Dw = -(γ / 2 * Dw) := by ring
    linarith
  have hDup : Dw ≤ 2 / γ * (T - B) := by
    have h := mul_le_mul_of_nonneg_left key hg.le
    have e : 2 / γ * (γ / 2 * Dw) = Dw := by field_simp
    linarith
  have hnn : 0 ≤ 2 / γ * (T - B) := mul_nonneg hg.le hTB
  have e2 : (T - B) * (1 + 2 / γ) = (T - B) + 2 / γ * (T - B) := by ring
  rw [abs_le, e2]
  constructor <;> linarith

/-- **Alternative proposal (adds hypotheses, flagged):** R1 with a bounded payoff and the
cliff at or below the minimum pay `c`. `hX` and `hcl` are **not** in the paper. This closes the
part of `gap_farActions` where `CliffAtOrBelowMinPay` holds; the example of
`H79R1RouteF.lean` (cliff at `w = 1 > c = 0`) is not covered. -/
theorem of_boundedPayoff_of_cliff (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hcl : CliffAtOrBelowMinPay M a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  exact M.lc_dominates_of_routeFAbove hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
    hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf (H.routeE_of_bounded hX)
    (routeFAbove_of_cliff M hconc hH2 hA (interior_subset hinterior) hcl)
    (H.routeI_of_bounded hX)

end HolmstromProofs.H79R1
