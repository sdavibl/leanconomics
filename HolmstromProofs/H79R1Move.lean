/-
`H79-R1` — moving the action without Borch.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 24.

The reference's case C (`dominates_caseC`, copied as `lc_dominates_caseC'` in `H79R1Cliff.lean`)
uses global Borch (`mrs ≡ α`) only to make the principal's cost term `t·∫ mrs·η·f_{a'}` of order
`t²`. Without Borch, `ell_near` makes that term `t·(ℓ₃ + o(1))`, with `ℓ₃ = ∫ mrs·η·f_a`, while along
a direction with `∫ η f_a = 0` and `∫ η (f_a' + κ f_a) = θ = ±1` the action moves by `a' − a = θ·e`
with `e ∈ [t/(16Kq), (1 + 3/k)·t]` (`aux_r1_caseC_loc`). The principal gains `R·θ·e − t·ℓ₃ + o(t)`,
positive when `ℓ₃ < θ·R·c` and `ℓ₃ < θ·R·B`, with `c = 1/(16Kq)` and `B = 1 + 3/k`
(`lcm_dominates_move`); the agent gains `t²/(8Kq)`, as in the reference.

Declarations with the `lcm` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
-/
import HolmstromProofs.H79R1Stable

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- **Knife-edge stable profile** (the residual after moving the action; flagged, ours, since
18/12): global Borch, or `q/U'(s) = γ₁ f_a + γ₂ (f_a' + κ f_a) + γ₃ mrs·f_a` a.e. with the signs of
`StableProfileSpanned` and, for some `c, B > 0`, `γ₂` between `min (R·c) (R·B)·|γ₃|` and
`max (R·c) (R·B)·|γ₃|`, where `R = ∫ G(x − s)·f_a'` is the principal's marginal value of the
action. With the exact curvature `2k` of the agent's utility at `a` the band would be the single
value `γ₂ = R·|γ₃|/(2k)`. -/
def StableProfileKnife (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (q : ℝ × Y → ℝ) : Prop :=
  (∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) ∨
  ∃ γ₁ γ₂ γ₃ c B : ℝ, ((0 ≤ γ₁ ∧ γ₃ ≤ 0) ∨ (0 ≤ γ₂ ∧ γ₃ = 0)) ∧ 0 < c ∧ 0 < B ∧
    min ((∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) * c)
      ((∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) * B) * (-γ₃) ≤ γ₂ ∧
    γ₂ ≤ max ((∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) * c)
      ((∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) * B) * (-γ₃) ∧
    ∀ᵐ p ∂M.ν, M.stableWeight s a q p = γ₁ * M.f p.1 p.2 a +
      γ₂ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
      γ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a)

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- **Moving the action without Borch.** There are constants `c, B > 0` (from the quadratic
growth and lower bound of the agent's choice) such that every bounded direction living on a good
set, keeping the far actions out for small `t ≥ 0`, with `∫ η f_a = 0`,
`∫ η (f_a' + κ f_a) = θ = ±1` and principal's first-order cost `ℓ₃ = ∫ mrs·η·f_a` below both
`θ·R·c` and `θ·R·B` (`R = ∫ G(x − s)·f_a'`), gives the domination. -/
lemma lcm_dominates_move (hRE : auxR1RouteE M s a) (hRI : auxR1RouteI M s a) :
    ∃ c > 0, ∃ B > 0, ∀ θ : ℝ, (θ = 1 ∨ θ = -1) → ∀ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ),
      lcFarExclPos M s a η → AEStronglyMeasurable η M.ν → 0 ≤ C →
      (∀ᵐ p ∂M.ν, |η p| ≤ C) → (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) →
      ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0 →
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = θ →
      ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν <
        θ * (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) * c →
      ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν <
        θ * (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν) * B →
      ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨k, hk, rq, hrq, hq⟩ := H.hquad
  obtain ⟨Kq, hKq, rql, hrql, hql⟩ := H.hquadlb
  refine ⟨1 / (16 * Kq), by positivity, 1 + 3 / k, by positivity, ?_⟩
  intro θ hθ η C n hfar hηm hC0 hC hn h1 h2 h3c h3B
  have hθθ : θ * θ = 1 := by rcases hθ with h | h <;> rw [h] <;> norm_num
  have hθa : |θ| = 1 := by rcases hθ with h | h <;> rw [h] <;> norm_num
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set R : ℝ := ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν with hR
  set B₁ : ℝ := 1 + 3 / k with hB₁
  have hB₁pos : 0 < B₁ := by positivity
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
  have hL₃c : L₃ < θ * R * (1 / (16 * Kq)) := h3c
  have hL₃B : L₃ < θ * R * B₁ := h3B
  set m₀ : ℝ := min (θ * R * (1 / (16 * Kq))) (θ * R * B₁) with hm₀
  have hlt : L₃ < m₀ := lt_min hL₃c hL₃B
  set g : ℝ := m₀ - L₃ with hg
  have hgpos : 0 < g := sub_pos.2 hlt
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
  have hcPpos : 0 < g / (8 * B₁) := by positivity
  obtain ⟨rP, hrP, hPr⟩ := H.principal_rate' hcPpos
  obtain ⟨r₃, hr₃, hell⟩ := H.ell_near hψm (by positivity) hψC hψn (ε := g / 8) (by positivity)
  obtain ⟨ρw, hρw, hBR⟩ := H.lc_best_response hRE hfar hηm hC0 hC hn
  obtain ⟨ρ₀, hρ₀, hsub₀⟩ := H.window
  set ρ : ℝ := min (min (min ρN rq) (min (rI / 2) (rP / 2))) (min ρw r₃) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρN' : ρ ≤ ρN := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρq : ρ ≤ rq := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρI : ρ ≤ rI / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρP : ρ ≤ rP / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρw' : ρ ≤ ρw := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t₁, ht₁, hBRt⟩ := hBR ρ hρpos hρw'
  have hPP := H.pert_principal hηm hC0 hC hn (ε := g / 8) (by positivity)
  set hm : ℝ := min (min ρN rql) ρ₀ with hhm
  have hmpos : 0 < hm := by positivity
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∀ b ∈ M.A, Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν →
        Integrable (fun p => M.G (p.1 - SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) *
          M.f p.1 p.2 b) M.ν ∧
        |M.principalEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
          M.principalEU (payoffOnly s) b +
          t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 b ∂M.ν| ≤
            g / 8 * |t|) ∧
        t < t₀ ∧ t < t₁ ∧ t < K⁻¹ ^ 2 / 2 / (C + 1) ∧ t < 4 * Kq * hm) ∧ t ∈ Ioi 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact hPP.and ((eventually_lt_nhds ht₀).and ((eventually_lt_nhds ht₁).and
      ((eventually_lt_nhds (by positivity)).and (eventually_lt_nhds (by positivity)))))
  obtain ⟨t, ⟨hPt, htt₀, htt₁, htK, hth⟩, htpos⟩ := hev.exists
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
  -- the test point `a + θ·h`
  set h : ℝ := t / (4 * Kq) with hh
  have hhpos : 0 < h := by positivity
  have hhm' : h < hm := by rw [hh, div_lt_iff₀ (by positivity)]; linarith
  have hhN : h ≤ ρN := hhm'.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhq : h ≤ rql := hhm'.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh0 : h ≤ ρ₀ := hhm'.le.trans (min_le_right _ _)
  have hθh : |θ * h| = h := by rw [abs_mul, hθa, one_mul, abs_of_pos hhpos]
  have hθh' := abs_le.1 (hθh.le.trans hh0)
  have hb₁A : a + θ * h ∈ M.A := hsub₀ ⟨by linarith [hθh'.1], by linarith [hθh'.2]⟩
  have hah : |a + θ * h - a| = h := by rw [add_sub_cancel_left, hθh]
  have e1 : t * (θ * h) * θ = t * h := by linear_combination (t * h) * hθθ
  have hN1 := hNE t (by rw [hta]; exact htt₀.le) (a + θ * h) hb₁A (by rw [hah]; exact hhN)
  rw [hΔa, h2, hah, hta, add_sub_cancel_left, sub_zero, e1] at hN1
  have hql' := hql (a + θ * h) hb₁A (by rw [hah]; exact hhq)
  have e2 : (θ * h) ^ 2 = h ^ 2 := by linear_combination h ^ 2 * hθθ
  rw [add_sub_cancel_left, e2] at hql'
  have hbump := aux_r1_caseC_bump hKq ht hh hεA hql' hN1
  have hge : M.agentEU σ (a + θ * h) ≤ M.agentEU σ a' := hmax.2 (a + θ * h) hb₁A
  have hagent : M.agentEU (payoffOnly s) a + t ^ 2 / (8 * Kq) ≤ M.agentEU σ a' := by linarith
  -- location: `θ·(a' − a) ∈ [t/(16Kq), B₁·t]`
  have hN2 := hNE t (by rw [hta]; exact htt₀.le) a' ha'A (he.trans hρN')
  rw [hΔa, h2, hta, sub_zero] at hN2
  set e : ℝ := θ * (a' - a) with he_def
  have hea : |a' - a| = |e| := by rw [he_def, abs_mul, hθa, one_mul]
  have hte : t * (a' - a) * θ = t * e := by rw [he_def]; ring
  have hee : (a' - a) ^ 2 = e ^ 2 := by
    rw [he_def]; linear_combination (-(a' - a) ^ 2) * hθθ
  rw [hte, hea] at hN2
  have hq' := hq a' ha'A (he.trans hρq)
  rw [hee] at hq'
  have hstar : t ^ 2 / (8 * Kq) ≤ -k * e ^ 2 + t * e + ε * t ^ 2 + ε * t * |e| := by
    have i1 := le_abs_self (M.agentEU σ a' - M.agentEU (payoffOnly s) a' - t * e)
    have e3 : ε * t * (t + |e|) = ε * t ^ 2 + ε * t * |e| := by ring
    rw [e3] at hN2
    have e4 : -k * e ^ 2 + t * e + ε * t ^ 2 + ε * t * |e| =
        -(k * e ^ 2) + t * e + (ε * t ^ 2 + ε * t * |e|) := by ring
    rw [e4]
    linarith
  obtain ⟨hlo, hup⟩ := aux_r1_caseC_loc hk hKq ht hεpos.le hε1 hεB hstar
  have hupB : |e| ≤ B₁ * t := hup
  have hae : a' - a = θ * e := by rw [he_def]; linear_combination (-(a' - a)) * hθθ
  -- the principal's gain from the move is at least `t·m₀`
  have hRe : t * m₀ ≤ R * (a' - a) := by
    have e5 : R * (a' - a) = θ * R * e := by rw [hae]; ring
    rw [e5]
    rcases le_or_gt 0 (θ * R) with hs | hs
    · have i1 : θ * R * (t / (16 * Kq)) ≤ θ * R * e := mul_le_mul_of_nonneg_left hlo hs
      have i2 : m₀ ≤ θ * R * (1 / (16 * Kq)) := min_le_left _ _
      have i3 : t * m₀ ≤ t * (θ * R * (1 / (16 * Kq))) := mul_le_mul_of_nonneg_left i2 ht.le
      have e6 : t * (θ * R * (1 / (16 * Kq))) = θ * R * (t / (16 * Kq)) := by ring
      linarith
    · have heB : e ≤ B₁ * t := (le_abs_self e).trans hupB
      have i1 : θ * R * (B₁ * t) ≤ θ * R * e := mul_le_mul_of_nonpos_left heB hs.le
      have i2 : m₀ ≤ θ * R * B₁ := min_le_right _ _
      have i3 : t * m₀ ≤ t * (θ * R * B₁) := mul_le_mul_of_nonneg_left i2 ht.le
      have e6 : t * (θ * R * B₁) = θ * R * (B₁ * t) := by ring
      linarith
  -- the principal
  have hGs := hInt a' ha'A (by linarith [he, hρI])
  obtain ⟨hint', hPa'⟩ := hPt a' ha'A hGs
  rw [hta] at hPa'
  have hrate := hPr a' ha'A (by linarith [he, hρP])
  have hl3 := hell a' ha'A (he.trans hρ3)
  have hl3' : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν ≤
      L₃ + g / 8 := by
    have := le_abs_self ((∫ p, ψ p * M.f p.1 p.2 a' ∂M.ν) - L₃)
    change (∫ p, ψ p * M.f p.1 p.2 a' ∂M.ν) ≤ _
    linarith
  have hupa : |a' - a| ≤ B₁ * t := by rw [hea]; exact hupB
  have hcP : g / (8 * B₁) * |a' - a| ≤ g / 8 * t := by
    calc g / (8 * B₁) * |a' - a| ≤ g / (8 * B₁) * (B₁ * t) :=
          mul_le_mul_of_nonneg_left hupa hcPpos.le
      _ = g / 8 * t := by field_simp
  have hgt : t * g = t * m₀ - t * L₃ := by rw [hg]; ring
  have hgt0 : 0 < t * g := mul_pos ht hgpos
  refine ⟨σ, a', H.pert_inClass hηm hC hn ht1, hint', hmax, ?_, ?_⟩
  · have r1 := neg_abs_le (M.principalEU (payoffOnly s) a' - M.principalEU (payoffOnly s) a -
      R * (a' - a))
    have r2 := neg_abs_le (M.principalEU σ a' - M.principalEU (payoffOnly s) a' +
      t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a' ∂M.ν)
    have r3 : t * ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
        M.f p.1 p.2 a' ∂M.ν ≤ t * (L₃ + g / 8) := mul_le_mul_of_nonneg_left hl3' ht.le
    linarith
  · have : 0 < t ^ 2 / (8 * Kq) := by positivity
    linarith

/-- **Moving alternative under a stable profile.** For a sign `θ = ±1` and a level `lam`: either
a bounded direction on a good set has `∫ η f_a = 0`, `∫ η (f_a' + κ f_a) = θ`,
`∫ mrs·η·f_a < lam` and `∫ η·q/U'(s) < 0`; or global Borch; or
`q/U'(s) = γ₁ f_a + γ₂ (f_a' + κ f_a) + γ₃ mrs·f_a` a.e. with `γ₃ ≤ 0` and `θ·γ₂ ≥ lam·|γ₃|`.
Four-functional alternative with weights `θ (f_a' + κ f_a)`, `f_a`,
`mrs·f_a − lam·θ·(f_a' + κ f_a)` and `q/U'(s)`; with `ψ₄ = 0` the certificate makes the score a
function of `x` (against `no16`) or gives Borch. -/
lemma lcm_direction_or_certificate {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q)
    {θ : ℝ} (hθ : θ = 1 ∨ θ = -1) (lam : ℝ) :
    (∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) ∧
      ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0 ∧
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = θ ∧
      ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < lam ∧
      ∫ p, η p * M.stableWeight s a q p ∂M.ν < 0) ∨
    (∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) ∨
    (∃ γ₁ γ₂ γ₃ : ℝ, γ₃ ≤ 0 ∧ -lam * γ₃ ≤ θ * γ₂ ∧
      ∀ᵐ p ∂M.ν, M.stableWeight s a q p = γ₁ * M.f p.1 p.2 a +
        γ₂ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
        γ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a)) := by
  classical
  have hθθ : θ * θ = 1 := by rcases hθ with h | h <;> rw [h] <;> norm_num
  have hθ0 : θ ≠ 0 := by rcases hθ with h | h <;> rw [h] <;> norm_num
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
  have hw₃ : ∀ n, IntegrableOn
      (fun p : ℝ × Y => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a)
      (E n) M.ν := by
    intro n
    refine Integrable.bdd_mul (c := (n : ℝ) + 1) (H.hdens a H.haA).1.restrict
      H.aemeas_mrs.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact hp.1.2.2.2.2.1
  have hw₄ : ∀ n, IntegrableOn (M.stableWeight s a q) (E n) M.ν :=
    fun n => H.lcs_weight_integrableOn hst n
  have hg₁ : ∀ n, IntegrableOn
      (fun p : ℝ × Y => θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a))
      (E n) M.ν := fun n => (hw₂ n).const_mul θ
  have hg₃ : ∀ n, IntegrableOn
      (fun p : ℝ × Y => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
        lam * θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) (E n) M.ν :=
    fun n => (hw₃ n).sub ((hw₂ n).const_mul (lam * θ))
  rcases aux_four_alternative hE H.good_null H.good_cover hg₁ hw₁ hg₃ hw₄ with
    ⟨η, hηT, h1, h2, h3, h4⟩ | ⟨ψ₁, ψ₂, ψ₃, ψ₄, hψ₁, hψ₃, hψ₄, hψ, hid⟩
  · left
    have iw₂ : Integrable (fun p => η p *
        (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) M.ν :=
      aux_gen_integrable_mul_of_mem hw₂ hηT
    have iw₃ : Integrable (fun p => η p *
        (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a)) M.ν :=
      aux_gen_integrable_mul_of_mem hw₃ hηT
    obtain ⟨hm, ⟨C₁, hC₁⟩, ⟨n, hn⟩⟩ := hηT
    set I₂ : ℝ := ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν
      with hI₂
    set I₃ : ℝ := ∫ p, η p * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) ∂M.ν
      with hI₃
    have hS : ∫ p, η p * (θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) ∂M.ν =
        θ * I₂ := by
      rw [hI₂, ← integral_const_mul]; congr 1; funext p; ring
    have h3' : ∫ p, η p * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
        lam * θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) ∂M.ν =
        I₃ - lam * θ * I₂ := by
      have e : (fun p => η p * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
          lam * θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a))) =
          fun p => η p * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) -
            lam * θ * (η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) := by
        funext p; ring
      rw [e, integral_sub iw₃ (iw₂.const_mul (lam * θ)), integral_const_mul]
    rw [hS] at h1
    rw [h3'] at h3
    have hI₂S : I₂ = θ * (θ * I₂) := by rw [← mul_assoc, hθθ, one_mul]
    have hI₃S : I₃ < lam * (θ * I₂) := by
      have e : lam * θ * I₂ = lam * (θ * I₂) := by ring
      linarith
    set S : ℝ := θ * I₂ with hSdef
    set c : ℝ := S⁻¹ with hc
    have hcpos : 0 < c := inv_pos.2 h1
    set C : ℝ := max C₁ 0 with hCdef
    have hC0 : 0 ≤ C := le_max_right _ _
    have hC : ∀ᵐ p ∂M.ν, |η p| ≤ C := by
      filter_upwards [hC₁] with p hp
      rw [← Real.norm_eq_abs]; exact hp.trans (le_max_left _ _)
    set η' : ℝ × Y → ℝ := fun p => c * η p with hη'
    have hm' : AEStronglyMeasurable η' M.ν := hm.const_mul c
    have hC' : ∀ᵐ p ∂M.ν, |η' p| ≤ c * C := by
      filter_upwards [hC] with p hp
      simp only [hη', abs_mul, abs_of_pos hcpos]
      exact mul_le_mul_of_nonneg_left hp hcpos.le
    have hn' : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η' p = 0 := by
      filter_upwards [hn] with p hp hpg
      simp only [hη', hp hpg, mul_zero]
    have hint : ∀ w : ℝ × Y → ℝ, ∫ p, η' p * w p ∂M.ν = c * ∫ p, η p * w p ∂M.ν := by
      intro w
      rw [← integral_const_mul]
      congr 1; funext p; simp only [hη']; ring
    have hcS : c * S = 1 := by rw [hc]; exact inv_mul_cancel₀ h1.ne'
    refine ⟨η', c * C, n, hm', by positivity, hC', hn', ?_, ?_, ?_, ?_⟩
    · rw [hint (fun p => M.f p.1 p.2 a), h2, mul_zero]
    · rw [hint (fun p => M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)]
      change c * I₂ = θ
      rw [hI₂S, mul_left_comm, hcS, mul_one]
    · have e : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η' p * M.f p.1 p.2 a ∂M.ν =
          c * I₃ := by
        rw [hI₃, ← hint (fun p => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 *
          M.f p.1 p.2 a)]
        congr 1; funext p; ring
      rw [e]
      have i1 : c * I₃ < c * (lam * S) := mul_lt_mul_of_pos_left hI₃S hcpos
      have e2 : c * (lam * S) = lam := by rw [mul_left_comm, hcS, mul_one]
      linarith
    · rw [hint]; exact mul_neg_of_pos_of_neg hcpos h4
  · right
    rcases hψ₄.lt_or_eq with h4 | h4
    · right
      refine ⟨-ψ₂ / ψ₄, θ * ((lam * ψ₃ - ψ₁) / ψ₄), -ψ₃ / ψ₄, ?_, ?_, ?_⟩
      · have := div_nonneg hψ₃ h4.le
        rw [neg_div]; linarith
      · have e1 : θ * (θ * ((lam * ψ₃ - ψ₁) / ψ₄)) = (lam * ψ₃ - ψ₁) / ψ₄ := by
          rw [← mul_assoc, hθθ, one_mul]
        have e2 : -lam * (-ψ₃ / ψ₄) = lam * ψ₃ / ψ₄ := by ring
        have e3 : (lam * ψ₃ - ψ₁) / ψ₄ = lam * ψ₃ / ψ₄ + -ψ₁ / ψ₄ := by ring
        have := div_nonneg (neg_nonneg.2 hψ₁) h4.le
        rw [e1, e2, e3]; linarith
      · filter_upwards [hid] with p hp
        have hp' : ψ₁ * (θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) +
            ψ₂ * M.f p.1 p.2 a +
            ψ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
              lam * θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) +
            ψ₄ * M.stableWeight s a q p = 0 := hp
        have e1 : ψ₄ * (-ψ₂ / ψ₄) = -ψ₂ := by field_simp
        have e2 : ψ₄ * (θ * ((lam * ψ₃ - ψ₁) / ψ₄)) = θ * (lam * ψ₃ - ψ₁) := by field_simp
        have e3 : ψ₄ * (-ψ₃ / ψ₄) = -ψ₃ := by field_simp
        have key : ψ₄ * (M.stableWeight s a q p - (-ψ₂ / ψ₄ * M.f p.1 p.2 a +
            θ * ((lam * ψ₃ - ψ₁) / ψ₄) *
              (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
            -ψ₃ / ψ₄ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a))) = 0 := by
          linear_combination hp' - M.f p.1 p.2 a * e1 -
            (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) * e2 -
            (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) * e3
        exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left h4.ne')
    · subst h4
      by_cases hd : ψ₁ - lam * ψ₃ = 0
      · left
        have hψ₁' : ψ₁ = lam * ψ₃ := by linarith
        have hψ₃ne : ψ₃ ≠ 0 := by
          intro h3
          rcases hψ with h | h | h
          · exact h (by rw [hψ₁', h3, mul_zero])
          · exact h h3
          · exact h rfl
        refine ⟨-ψ₂ / ψ₃, ?_⟩
        filter_upwards [hid, H.support H.haA] with p hp hfp
        have hp' : ψ₁ * (θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) +
            ψ₂ * M.f p.1 p.2 a +
            ψ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
              lam * θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) +
            0 * M.stableWeight s a q p = 0 := hp
        rw [hψ₁'] at hp'
        have e : ψ₃ * (-ψ₂ / ψ₃) = -ψ₂ := by field_simp
        have key : ψ₃ * ((SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 - -ψ₂ / ψ₃) *
            M.f p.1 p.2 a) = 0 := by
          linear_combination hp' - M.f p.1 p.2 a * e
        have k2 := (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hψ₃ne)).resolve_right
          hfp.ne'
        linarith
      · exfalso
        have hθd : θ * (ψ₁ - lam * ψ₃) ≠ 0 := mul_ne_zero hθ0 hd
        refine H.lcs_not_score (φ := fun x => -(ψ₂ + ψ₃ * SignalModel.auxGenMrs
          (M.auxR1Shadow a) s x) / (θ * (ψ₁ - lam * ψ₃)) - auxR1Kappa M s a x) ?_
        filter_upwards [hid] with p hp
        have hp' : ψ₁ * (θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) +
            ψ₂ * M.f p.1 p.2 a +
            ψ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
              lam * θ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) +
            0 * M.stableWeight s a q p = 0 := hp
        have e : θ * (ψ₁ - lam * ψ₃) * (-(ψ₂ + ψ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) /
            (θ * (ψ₁ - lam * ψ₃))) = -(ψ₂ + ψ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) :=
          by field_simp
        have key : θ * (ψ₁ - lam * ψ₃) * (M.fa p.1 p.2 a -
            (-(ψ₂ + ψ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) / (θ * (ψ₁ - lam * ψ₃)) -
              auxR1Kappa M s a p.1) * M.f p.1 p.2 a) = 0 := by
          linear_combination hp' - M.f p.1 p.2 a * e
        exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hθd)

/-- **Uniqueness of the representation without Borch.** Two a.e. representations of `q/U'(s)` on
`f_a`, `f_a' + κ f_a`, `mrs·f_a` have the same second and third coefficients: a different second
one makes the score at `a` a function of `x` (`no16`), a different third one gives global Borch. -/
lemma lcm_rep_unique
    (hnb : ¬ ∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α)
    {q : ℝ × Y → ℝ} {γ₁ γ₂ γ₃ δ₁ δ₂ δ₃ : ℝ}
    (hγ : ∀ᵐ p ∂M.ν, M.stableWeight s a q p = γ₁ * M.f p.1 p.2 a +
      γ₂ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
      γ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a))
    (hδ : ∀ᵐ p ∂M.ν, M.stableWeight s a q p = δ₁ * M.f p.1 p.2 a +
      δ₂ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
      δ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a)) :
    γ₂ = δ₂ ∧ γ₃ = δ₃ := by
  have hdiff : ∀ᵐ p ∂M.ν, (γ₁ - δ₁) * M.f p.1 p.2 a +
      (γ₂ - δ₂) * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
      (γ₃ - δ₃) * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) = 0 := by
    filter_upwards [hγ, hδ] with p h1 h2
    linear_combination h2 - h1
  have h2eq : γ₂ = δ₂ := by
    by_contra hne
    have hd : γ₂ - δ₂ ≠ 0 := sub_ne_zero.2 hne
    refine H.lcs_not_score (φ := fun x => -((γ₁ - δ₁) + (γ₃ - δ₃) *
      SignalModel.auxGenMrs (M.auxR1Shadow a) s x) / (γ₂ - δ₂) - auxR1Kappa M s a x) ?_
    filter_upwards [hdiff] with p hp
    have e : (γ₂ - δ₂) * (-((γ₁ - δ₁) + (γ₃ - δ₃) *
        SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) / (γ₂ - δ₂)) =
        -((γ₁ - δ₁) + (γ₃ - δ₃) * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) := by
      field_simp
    have key : (γ₂ - δ₂) * (M.fa p.1 p.2 a - (-((γ₁ - δ₁) + (γ₃ - δ₃) *
        SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) / (γ₂ - δ₂) - auxR1Kappa M s a p.1) *
          M.f p.1 p.2 a) = 0 := by
      linear_combination hp - M.f p.1 p.2 a * e
    exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hd)
  refine ⟨h2eq, ?_⟩
  by_contra hne
  have hd : γ₃ - δ₃ ≠ 0 := sub_ne_zero.2 hne
  apply hnb
  refine ⟨-(γ₁ - δ₁) / (γ₃ - δ₃), ?_⟩
  filter_upwards [hdiff, H.support H.haA] with p hp hfp
  rw [h2eq, sub_self, zero_mul, add_zero] at hp
  have e : (γ₃ - δ₃) * (-(γ₁ - δ₁) / (γ₃ - δ₃)) = -(γ₁ - δ₁) := by field_simp
  have key : (γ₃ - δ₃) * ((SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 -
      -(γ₁ - δ₁) / (γ₃ - δ₃)) * M.f p.1 p.2 a) = 0 := by
    linear_combination hp - M.f p.1 p.2 a * e
  have k2 := (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hd)).resolve_right hfp.ne'
  linarith

/-- **Stable spanned profile: domination by moving the action, or knife edge.** Without global
Borch, moving the action up (`θ = 1`, level `min (R·c) (R·B)`) or down (`θ = −1`, level
`min (−R·c) (−R·B)`) dominates unless the certificates give `γ₂ ≥ min (R·c) (R·B)·|γ₃|` and
`γ₂ ≤ max (R·c) (R·B)·|γ₃|`; by uniqueness these are the coefficients of the spanned profile. -/
lemma lcm_dominates_or_knife (hRE : auxR1RouteE M s a) (hRI : auxR1RouteI M s a)
    {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q)
    (hsp : M.StableProfileSpanned s a q) :
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) ∨
    M.StableProfileKnife s a q := by
  by_cases hb : ∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α
  · exact Or.inr (Or.inl hb)
  obtain ⟨c, hc, B, hB, hmove⟩ := H.lcm_dominates_move hRE hRI
  set R : ℝ := ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν with hR
  rcases H.lcm_direction_or_certificate hst (θ := 1) (Or.inl rfl)
      (min (1 * R * c) (1 * R * B)) with
    ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3, h4⟩ | hb' | ⟨δ₁, δ₂, δ₃, hδ₃, hδ, hrepδ⟩
  · exact Or.inl (hmove 1 (Or.inl rfl) η C n (H.lcs_far_excluded hst hm hC0 hC hn h4) hm hC0
      hC hn h1 h2 (h3.trans_le (min_le_left _ _)) (h3.trans_le (min_le_right _ _)))
  · exact absurd hb' hb
  rcases H.lcm_direction_or_certificate hst (θ := -1) (Or.inr rfl)
      (min (-1 * R * c) (-1 * R * B)) with
    ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3, h4⟩ | hb' | ⟨ε₁, ε₂, ε₃, hε₃, hε, hrepε⟩
  · exact Or.inl (hmove (-1) (Or.inr rfl) η C n (H.lcs_far_excluded hst hm hC0 hC hn h4) hm
      hC0 hC hn h1 h2 (h3.trans_le (min_le_left _ _)) (h3.trans_le (min_le_right _ _)))
  · exact absurd hb' hb
  obtain ⟨γ₁, γ₂, γ₃, hsg, hrep⟩ := hsp
  obtain ⟨e2, e3⟩ := H.lcm_rep_unique hb hrep hrepδ
  obtain ⟨f2, f3⟩ := H.lcm_rep_unique hb hrep hrepε
  rw [← e2, ← e3] at hδ
  rw [← f2, ← f3] at hε
  refine Or.inr (Or.inr ⟨γ₁, γ₂, γ₃, c, B, hsg, hc, hB, ?_, ?_, hrep⟩)
  · have e : min (1 * R * c) (1 * R * B) = min (R * c) (R * B) := by simp only [one_mul]
    rw [e] at hδ
    linarith
  · have e : min (-1 * R * c) (-1 * R * B) = -max (R * c) (R * B) := by
      rw [show -1 * R * c = -(R * c) by ring, show -1 * R * B = -(R * B) by ring, min_neg_neg]
    rw [e] at hε
    linarith

end AuxR1Setup

/-- **R1 from a stable spanned profile that is not knife-edge**: `RouteE`, `RouteI` and a stable
profile `q`, spanned (`StableProfileSpanned`) but not `StableProfileKnife`. -/
lemma lcm_dominates_of_notKnife (M : GeneralSignalModel Y) (hdens : M.Density)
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
    {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q)
    (hsp : M.StableProfileSpanned s a q) (hnk : ¬ M.StableProfileKnife s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  exact (H.lcm_dominates_or_knife hRE hRI hst hsp).resolve_right hnk

end GeneralSignalModel

end Papers.Holmstrom1979
