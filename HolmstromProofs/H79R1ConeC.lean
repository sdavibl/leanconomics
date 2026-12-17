/-
`H79-R1` — the reference's case C (first-best sharing) restricted to the complement of a set `Z`.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 16.5.

The reference's `dominates_caseC` uses the global constant marginal rate of substitution
`mrs ≡ α` twice: to get `α > 0` and `R = ∫ G(x − s)·f_a > 0` (Borch's rule, `R_pos`), and to
write `∫ mrs·η·f_{a'} = α·∫ η·f_{a'}`. The second use only needs `mrs = α` where `η ≠ 0`.
`lcz_dominates_caseC` takes `α > 0`, `R > 0` and `mrs = α` on the support of `η` as hypotheses.

A direction `η` vanishing on `Z` with `∫ η f = 0` and `∫ η (f_a + κ f) = 1` exists unless the
score at `a` is a function of `x` on `Zᶜ` (`aux_cone_offZ_direction`, `lcz_offZ_direction`).
Such an `η` lies in the cone of `H79R1ConeFar.lean` (it is `≤ 0` on `Z`), so the far actions are
excluded under `ConeTemptationBounded`.
-/
import HolmstromProofs.H79R1ConeFar

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

section OffZ

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α}

/-- **A direction living off `Z`.** If `w₁` and `w₂` are linearly independent on `Zᶜ` (no
nontrivial combination vanishes a.e. there), some test function vanishing on `Z` has
`∫ η w₁ = 0` and `∫ η w₂ = 1`. -/
theorem aux_cone_offZ_direction (hE : Monotone E) (hEm : ∀ n, NullMeasurableSet (E n) μ)
    (hcov : ∀ᵐ p ∂μ, ∃ n, p ∈ E n) {Z : Set α} (hZ : MeasurableSet Z) {w₁ w₂ : α → ℝ}
    (hw₁ : ∀ n, IntegrableOn w₁ (E n) μ) (hw₂ : ∀ n, IntegrableOn w₂ (E n) μ)
    (hind : ∀ u v : ℝ, (∀ᵐ p ∂μ, p ∉ Z → u * w₁ p + v * w₂ p = 0) → u = 0 ∧ v = 0) :
    ∃ η ∈ auxGenTest μ E hE, (∀ᵐ p ∂μ, p ∈ Z → η p = 0) ∧
      ∫ p, η p * w₁ p ∂μ = 0 ∧ ∫ p, η p * w₂ p ∂μ = 1 := by
  classical
  have hw₁' : ∀ n, IntegrableOn (Zᶜ.indicator w₁) (E n) μ := fun n => (hw₁ n).indicator hZ.compl
  have hw₂' : ∀ n, IntegrableOn (Zᶜ.indicator w₂) (E n) μ := fun n => (hw₂ n).indicator hZ.compl
  set ℓ₁ := auxGenEll hE (Zᶜ.indicator w₁) hw₁' with hℓ₁
  set ℓ₂ := auxGenEll hE (Zᶜ.indicator w₂) hw₂' with hℓ₂
  set L : auxGenTest μ E hE →ₗ[ℝ] ℝ × ℝ := ℓ₁.prod ℓ₂ with hL
  -- `L` is onto
  have hsurj : LinearMap.range L = ⊤ := by
    by_contra hne
    obtain ⟨g, hg0, hgk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set u := g (1, 0) with hu
    set v := g (0, 1) with hv
    have hgxy : ∀ x y : ℝ, g (x, y) = u * x + v * y := by
      intro x y
      have e : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hu, ← hv]; ring
    have hW : ∀ n, IntegrableOn (fun p => Zᶜ.indicator (fun p => u * w₁ p + v * w₂ p) p) (E n) μ :=
      fun n => (((hw₁ n).const_mul u).add ((hw₂ n).const_mul v)).indicator hZ.compl
    have h0 : ∀ η ∈ auxGenTest μ E hE,
        ∫ p, η p * Zᶜ.indicator (fun p => u * w₁ p + v * w₂ p) p ∂μ = 0 := by
      intro η hη
      have hk : g (L ⟨η, hη⟩) = 0 := hgk ⟨⟨η, hη⟩, rfl⟩
      have hLη : L ⟨η, hη⟩ = (∫ p, η p * Zᶜ.indicator w₁ p ∂μ, ∫ p, η p * Zᶜ.indicator w₂ p ∂μ) :=
        rfl
      rw [hLη, hgxy] at hk
      have i1 := aux_gen_integrable_mul_of_mem hw₁' hη
      have i2 := aux_gen_integrable_mul_of_mem hw₂' hη
      have e : (fun p => η p * Zᶜ.indicator (fun p => u * w₁ p + v * w₂ p) p) =
          fun p => u * (η p * Zᶜ.indicator w₁ p) + v * (η p * Zᶜ.indicator w₂ p) := by
        funext p
        by_cases hp : p ∈ Zᶜ
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp]; ring
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp,
            Set.indicator_of_notMem hp]; ring
      rw [e, integral_add (i1.const_mul u) (i2.const_mul v), integral_const_mul,
        integral_const_mul]
      exact hk
    have hz := aux_gen_ae_eq_zero_of_ell (hE := hE) hEm hcov hW h0
    have huv := hind u v (by
      filter_upwards [hz] with p hp hpZ
      have := hp
      simp only [Pi.zero_apply] at this
      rwa [Set.indicator_of_mem (show p ∈ Zᶜ from hpZ)] at this)
    apply hg0
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    rw [hgxy, huv.1, huv.2]; simp
  obtain ⟨⟨ξ, hξ⟩, hξL⟩ : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.range L := by rw [hsurj]; trivial
  have hξ1 : ∫ p, ξ p * Zᶜ.indicator w₁ p ∂μ = 0 := congrArg Prod.fst hξL
  have hξ2 : ∫ p, ξ p * Zᶜ.indicator w₂ p ∂μ = 1 := congrArg Prod.snd hξL
  have hcut : ∀ w : α → ℝ, (fun p => Zᶜ.indicator ξ p * w p) = fun p => ξ p * Zᶜ.indicator w p := by
    intro w
    funext p
    by_cases hp : p ∈ Zᶜ
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]; ring
  refine ⟨Zᶜ.indicator ξ, aux_cone_indicator_mem hξ hZ.compl,
    Eventually.of_forall fun p hpZ => ?_, ?_, ?_⟩
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hpZ)]
  · rw [hcut]; exact hξ1
  · rw [hcut]; exact hξ2

end OffZ

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- **First-best sharing off a usable `Z`** (the case C of the reference, off `Z`): the principal's
marginal return `R = ∫ G(x − s)·f_a` is nonzero, and some measurable `Z` has bounded cone
temptation, a score at `a` that is **not** a function of `x` on `Zᶜ`, and constant marginal rate of
substitution `mrs ≡ α > 0` on `Zᶜ`. -/
def ConeFirstBestAvailable (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0 ∧
  ∃ Z : Set (ℝ × Y), MeasurableSet Z ∧ M.ConeTemptationBounded s a Z ∧
    (¬ ∃ φ : ℝ → ℝ, ∀ᵐ p ∂M.ν, p ∉ Z → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a) ∧
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ p ∂M.ν, p ∉ Z → SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

-- Copy of `lc_dominates_caseC'` (`H79R1Cliff.lean`) with `mrs ≡ α` asked only where `η ≠ 0`,
-- and `α > 0`, `R > 0` taken as hypotheses (in the reference they come from `R_pos`).
lemma lcz_dominates_caseC (hRE : auxR1RouteE M s a)
    (hRI : auxR1RouteI M s a) {α : ℝ} (hαpos : 0 < α)
    (hRpos : 0 < ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν)
    {η : ℝ × Y → ℝ}
    (hαη : ∀ᵐ p ∂M.ν, η p ≠ 0 → SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α)
    (hfar : lcFarExclPos M s a η) {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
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
    filter_upwards [hαη] with p hp
    by_cases h0 : η p = 0
    · rw [h0]; ring
    · rw [hp h0]; ring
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

-- Mirror of `lcz_dominates_caseC`: `∫ η (f_a + κ f) = −1` and `R < 0`. The agent moves **down**
-- (`a' < a`), and the principal gains `(−R)·(a − a')`. Same proof with the test point `a − h`
-- and `a − a'` in place of `a' − a`.
lemma lcz_dominates_caseC_neg (hRE : auxR1RouteE M s a)
    (hRI : auxR1RouteI M s a) {α : ℝ} (hαpos : 0 < α)
    (hRneg : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν < 0)
    {η : ℝ × Y → ℝ}
    (hαη : ∀ᵐ p ∂M.ν, η p ≠ 0 → SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α)
    (hfar : lcFarExclPos M s a η) {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = -1) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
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
  obtain ⟨rP, hrP, hPr⟩ := H.principal_rate' (c := -R / 2) (by linarith)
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
  set εP : ℝ := -R / (64 * Kq) with hεP
  have hεPpos : 0 < εP := div_pos (by linarith) (by positivity)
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
  -- the test point `a − h`
  set h : ℝ := t / (4 * Kq) with hh
  have hhpos : 0 < h := by positivity
  have hhm : h < hm := by rw [hh, div_lt_iff₀ (by positivity)]; linarith
  have hhN : h ≤ ρN := hhm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhq : h ≤ rql := hhm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh0 : h ≤ ρ₀ := hhm.le.trans (min_le_right _ _)
  have hb₁A : a - h ∈ M.A := hsub₀ ⟨by linarith, by linarith⟩
  have hah : |a - h - a| = h := by
    rw [show a - h - a = -h by ring, abs_neg, abs_of_pos hhpos]
  have hN1 := hNE t (by rw [hta]; exact htt₀.le) (a - h) hb₁A (by rw [hah]; exact hhN)
  rw [hΔa, h2, hah, hta, sub_zero, show t * (a - h - a) * -1 = t * h by ring] at hN1
  have hql' := hql (a - h) hb₁A (by rw [hah]; exact hhq)
  rw [show (a - h - a) ^ 2 = h ^ 2 by ring] at hql'
  have hbump := aux_r1_caseC_bump hKq ht hh hεA hql' hN1
  have hge : M.agentEU σ (a - h) ≤ M.agentEU σ a' := hmax.2 (a - h) hb₁A
  have hagent : M.agentEU (payoffOnly s) a + t ^ 2 / (8 * Kq) ≤ M.agentEU σ a' := by linarith
  -- location, with `e = a − a'`
  have hN2 := hNE t (by rw [hta]; exact htt₀.le) a' ha'A (he.trans hρN')
  rw [hΔa, h2, hta, sub_zero, show t * (a' - a) * -1 = t * (a - a') by ring,
    abs_sub_comm a' a] at hN2
  have hq' := hq a' ha'A (he.trans hρq)
  rw [show (a' - a) ^ 2 = (a - a') ^ 2 by ring] at hq'
  have hstar : t ^ 2 / (8 * Kq) ≤ -k * (a - a') ^ 2 + t * (a - a') + ε * t ^ 2 +
      ε * t * |a - a'| := by
    have i1 := le_abs_self (M.agentEU σ a' - M.agentEU (payoffOnly s) a' - t * (a - a'))
    have e1 : ε * t * (t + |a - a'|) = ε * t ^ 2 + ε * t * |a - a'| := by ring
    rw [e1] at hN2
    have e2 : -k * (a - a') ^ 2 + t * (a - a') + ε * t ^ 2 + ε * t * |a - a'| =
        -(k * (a - a') ^ 2) + t * (a - a') + (ε * t ^ 2 + ε * t * |a - a'|) := by ring
    rw [e2]
    linarith
  obtain ⟨hlo, hup⟩ := aux_r1_caseC_loc hk hKq ht hεpos.le hε1 hεB hstar
  have he'pos : 0 < a - a' := lt_of_lt_of_le (by positivity) hlo
  -- the principal
  have hGs := hInt a' ha'A (by linarith [he, hρI])
  obtain ⟨hint', hPa'⟩ := hPt a' ha'A hGs
  rw [hta] at hPa'
  have hmrs : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν =
      α * ∫ p, η p * M.f p.1 p.2 a' ∂M.ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hαη] with p hp
    by_cases h0 : η p = 0
    · rw [h0]; ring
    · rw [hp h0]; ring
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
      mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hup) (by positivity)
    have i2 : α * |∫ p, η p * M.f p.1 p.2 a' ∂M.ν| ≤ α * ((|Fη| + K * C) * (B₁ * t)) :=
      mul_le_mul_of_nonneg_left (hphi'.trans i1) hαpos.le
    have e : t * (α * ((|Fη| + K * C) * (B₁ * t))) = Q * t ^ 2 := by rw [hQ]; ring
    calc t * (α * |∫ p, η p * M.f p.1 p.2 a' ∂M.ν|) ≤ t * (α * ((|Fη| + K * C) * (B₁ * t))) :=
          mul_le_mul_of_nonneg_left i2 ht.le
      _ = Q * t ^ 2 := e
  have hrate := hPr a' ha'A (by linarith [he, hρP])
  rw [abs_sub_comm a' a, abs_of_pos he'pos] at hrate
  refine ⟨σ, a', H.pert_inClass hηm hC hn ht1, hint', hmax, ?_, ?_⟩
  · have r1 := neg_abs_le (M.principalEU (payoffOnly s) a' - M.principalEU (payoffOnly s) a -
      R * (a' - a))
    have r2 := neg_abs_le (M.principalEU σ a' - M.principalEU (payoffOnly s) a' +
      t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν)
    have r3 := le_abs_self (t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
      M.f p.1 p.2 a' ∂M.ν)
    have r4 : -R / 2 * (t / (16 * Kq)) ≤ -R / 2 * (a - a') :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have r5 : -R / 2 * (t / (16 * Kq)) = 2 * (εP * t) := by rw [hεP]; field_simp; ring
    have r6a : Q * t < εP := by
      have e : t * (Q + 1) = Q * t + t := by ring
      linarith
    have r6 : Q * t ^ 2 < εP * t := by
      calc Q * t ^ 2 = (Q * t) * t := by ring
        _ < εP * t := mul_lt_mul_of_pos_right r6a ht
    have r7 : R * (a' - a) - -R / 2 * (a - a') = -R / 2 * (a - a') := by ring
    linarith
  · have : 0 < t ^ 2 / (8 * Kq) := by positivity
    linarith

/-- The direction of case C off `Z`: if the score at `a` is not a function of `x` on `Zᶜ`, some
bounded `η`, vanishing on `Z` and off a good set, has `∫ η f = 0` and `∫ η (f_a + κ f) = 1`. -/
lemma lcz_offZ_direction {Z : Set (ℝ × Y)} (hZm : MeasurableSet Z)
    (hscore : ¬ ∃ φ : ℝ → ℝ, ∀ᵐ p ∂M.ν, p ∉ Z → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a) :
    ∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) ∧
      (∀ᵐ p ∂M.ν, p ∈ Z → η p = 0) ∧
      ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0 ∧
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1 := by
  classical
  set E := auxR1Good M s a D with hEdef
  have hE : Monotone E := H.good_mono
  have hw₁ : ∀ n, IntegrableOn (fun p : ℝ × Y => M.f p.1 p.2 a) (E n) M.ν :=
    fun n => (H.hdens a H.haA).1.integrableOn
  have hw₂ : ∀ n, IntegrableOn
      (fun p : ℝ × Y => M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) (E n) M.ν := by
    intro n
    refine H.hreg.1.integrableOn.add ?_
    refine Integrable.bdd_mul (c := ((n : ℝ) + 1) ^ 2) (H.hdens a H.haA).1.restrict
      H.aemeas_kappa.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact H.good_kappa hp
  have hind : ∀ u v : ℝ, (∀ᵐ p ∂M.ν, p ∉ Z → u * M.f p.1 p.2 a +
      v * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) = 0) → u = 0 ∧ v = 0 := by
    intro u v huv
    by_cases hv : v = 0
    · subst hv
      refine ⟨?_, rfl⟩
      by_contra hu
      apply hscore
      refine ⟨fun _ => 0, ?_⟩
      filter_upwards [huv, H.support H.haA] with p hp hfp hpZ
      exfalso
      have e := hp hpZ
      rw [zero_mul, add_zero] at e
      exact (mul_ne_zero hu hfp.ne') e
    · exfalso
      apply hscore
      refine ⟨fun x => -(u / v + auxR1Kappa M s a x), ?_⟩
      filter_upwards [huv] with p hp hpZ
      have e := hp hpZ
      field_simp
      linarith
  obtain ⟨η, ⟨hm, ⟨C, hC⟩, ⟨n, hn⟩⟩, hηZ, h1, h2⟩ :=
    aux_cone_offZ_direction hE H.good_null H.good_cover hZm hw₁ hw₂ hind
  refine ⟨η, max C 0, n, hm, le_max_right _ _, ?_, hn, hηZ, h1, h2⟩
  filter_upwards [hC] with p hp
  rw [← Real.norm_eq_abs]; exact hp.trans (le_max_left _ _)

end AuxR1Setup

/-- **R1 from first-best sharing off a usable `Z`**: `RouteE`, `RouteI` and
`ConeFirstBestAvailable`. -/
lemma lcz_dominates_firstBest (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hFB : M.ConeFirstBestAvailable s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  obtain ⟨hR0, Z, hZm, hCT, hscore, α, hαpos, hα⟩ := hFB
  obtain ⟨η, C, n, hm, hC0, hC, hn, hηZ, h1, h2⟩ := H.lcz_offZ_direction hZm hscore
  rcases lt_or_gt_of_ne hR0 with hRneg | hRpos
  · -- `R < 0`: the mirrored direction `−η`, the agent moves down
    set η' : ℝ × Y → ℝ := fun p => -η p with hη'
    have hm' : AEStronglyMeasurable η' M.ν := hm.neg
    have hC' : ∀ᵐ p ∂M.ν, |η' p| ≤ C := by
      filter_upwards [hC] with p hp
      simp only [hη', abs_neg]; exact hp
    have hn' : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η' p = 0 := by
      filter_upwards [hn] with p hp hpg
      simp only [hη', hp hpg, neg_zero]
    have hZle : ∀ᵐ p ∂M.ν, p ∈ Z → η' p ≤ 0 := by
      filter_upwards [hηZ] with p hp hpZ
      simp only [hη', hp hpZ, neg_zero, le_refl]
    have hαη : ∀ᵐ p ∂M.ν, η' p ≠ 0 → SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α := by
      filter_upwards [hηZ, hα] with p hpZ hpα hη0
      exact hpα fun hp => hη0 (by simp only [hη', hpZ hp, neg_zero])
    have h1' : ∫ p, η' p * M.f p.1 p.2 a ∂M.ν = 0 := by
      simp only [hη', neg_mul, integral_neg, h1, neg_zero]
    have h2' : ∫ p, η' p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = -1 := by
      simp only [hη', neg_mul, integral_neg, h2]
    exact H.lcz_dominates_caseC_neg hRE hRI hαpos hRneg hαη
      (H.lcz_far_excluded hCT hm' hC0 hC' hn' hZle) hm' hC0 hC' hn' h1' h2'
  · have hZle : ∀ᵐ p ∂M.ν, p ∈ Z → η p ≤ 0 := by
      filter_upwards [hηZ] with p hp hpZ
      rw [hp hpZ]
    have hαη : ∀ᵐ p ∂M.ν, η p ≠ 0 → SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α := by
      filter_upwards [hηZ, hα] with p hpZ hpα hη0
      exact hpα fun hp => hη0 (hpZ hp)
    exact H.lcz_dominates_caseC hRE hRI hαpos hRpos hαη
      (H.lcz_far_excluded hCT hm hC0 hC hn hZle) hm hC0 hC hn h1 h2

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- **The residual after both cone cases.** If no cone direction is usable
(`¬ ConeDirectionAvailable`), no first-best sharing off a usable `Z` is available
(`¬ ConeFirstBestAvailable`), and `R ≠ 0`, then on **every** measurable `Z` with bounded cone
temptation the score at `a` is a function of `x` on `Zᶜ`. -/
lemma noCone_score (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
    {Z : Set (ℝ × Y)} (hZm : MeasurableSet Z) (hCT : M.ConeTemptationBounded s a Z) :
    ∃ φ : ℝ → ℝ, ∀ᵐ p ∂M.ν, p ∉ Z → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a := by
  by_contra hscore
  -- `w₂ ≢ 0` off `Z`, otherwise the score is `−κ`
  have hw₂Z : ¬ ∀ᵐ p ∂M.ν, p ∉ Z →
      M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a = 0 := by
    intro h
    apply hscore
    refine ⟨fun x => -auxR1Kappa M s a x, ?_⟩
    filter_upwards [h] with p hp hpZ
    have := hp hpZ
    linarith
  rcases H.noConeDirection_cases hCD hZm hCT hw₂Z with hφ | ⟨α, hαpos, hα, -⟩
  · exact hscore hφ
  · exact hFB ⟨hR0, Z, hZm, hCT, hscore, α, hαpos, hα⟩

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
