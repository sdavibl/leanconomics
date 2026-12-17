/-
`H79-R1` — far actions under a perturbation that only **lowers** the pay on a set `Z`.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 16.2.

If `η ≤ 0` on `Z` and `t ≥ 0`, the perturbed contract pays less than `s` on `Z` (the shadow utility
`H(·, a)` is strictly increasing on the reference's set `J`). By concavity of `H(·, b)`, those
states then change the utility of a high action `b` by at most
`|σ − s|·max(−∂H/∂w (s, b), 0)`: only a **negative** marginal utility can tempt. Off `Z` the bound
is the integrated temptation of `H79R1Temptation.lean`. `ConeTemptationBounded` bounds the sum.

With this, a cone direction (`aux_cone_trichotomy`, case A) gives the domination through the
one-sided `lc_dominates_caseA'` (`lcz_dominates_caseA`).
-/
import HolmstromProofs.H79R1Temptation
import HolmstromProofs.H79R1Cone

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

open Classical in
/-- The temptation weight on `Z`: on `Z` only the negative part of `∂H/∂w (s, b)`, off `Z` its
absolute value. -/
noncomputable def coneWeight (M : GeneralSignalModel Y) (s : ℝ → ℝ) (Z : Set (ℝ × Y)) (b : ℝ)
    (p : ℝ × Y) : ℝ :=
  if p ∈ Z then max (-deriv (fun w => M.H w b) (s p.1)) 0 else |deriv (fun w => M.H w b) (s p.1)|

lemma coneWeight_nonneg (M : GeneralSignalModel Y) (s : ℝ → ℝ) (Z : Set (ℝ × Y)) (b : ℝ)
    (p : ℝ × Y) : 0 ≤ M.coneWeight s Z b p := by
  unfold coneWeight
  split_ifs
  · exact le_max_right _ _
  · exact abs_nonneg _

/-- `IntegratedTemptationBounded` with weight `coneWeight`: off `Z` the integrated `|∂H/∂w|`, on
`Z` only its negative part. -/
def ConeTemptationBounded (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (Z : Set (ℝ × Y)) :
    Prop :=
  ∀ γ m ρ : ℝ, 0 < γ → 0 < ρ → ∃ L, ∀ b ∈ M.A, a + ρ ≤ b →
    Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
      (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b)) M.ν ∧
    ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
      (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b) p ∂M.ν ≤ L

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- With `t ≥ 0` and `η ≤ 0` on `Z`, the perturbed contract pays at most `s` on `Z`. -/
lemma lcz_sigma_le {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {Z : Set (ℝ × Y)}
    (hZ : ∀ᵐ p ∂M.ν, p ∈ Z → η p ≤ 0) :
    ∀ᵐ p ∂M.ν, p ∈ Z → SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 ≤ s p.1 := by
  filter_upwards [H.pert_ae hC hn ht, H.s_mem_J, hZ] with p hp hsJ hηZ hpZ
  by_contra hlt
  push Not at hlt
  have hmono := SignalModel.aux_gen_strictMonoOn_U_J H.std hsJ hp.2.2.2.2.2 hlt
  change M.H (s p.1) a < M.H (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2) a at hmono
  rw [hp.1] at hmono
  have : t * η p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (hηZ hpZ)
  linarith

/-- One-sided bound on the change of the agent's expected utility for a direction with `η ≤ 0`
on `Z` and `t ≥ 0`: only `coneWeight` counts. -/
lemma lcz_delta_le {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {Z : Set (ℝ × Y)}
    (hZ : ∀ᵐ p ∂M.ν, p ∈ Z → η p ≤ 0) {b : ℝ} (hb : b ∈ M.A)
    (hgi : Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹) (M.d + ((n : ℝ) + 1))}.indicator
      (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b)) M.ν) :
    M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
      M.agentEU (payoffOnly s) b ≤
    ((n : ℝ) + 1) * (|t| * C) *
      ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹) (M.d + ((n : ℝ) + 1))}.indicator
        (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b) p ∂M.ν := by
  set K : ℝ := (n : ℝ) + 1 with hK
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)} with hB
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσ
  have hσc := H.pert_inClass hηm hC hn ht
  rw [H.agentEU_sub hσc hb, ← integral_const_mul]
  have hli : Integrable (fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b) M.ν := by
    have := (hσc.2 b hb).sub (H.hsb.1.1.2 b hb)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffOnly]; ring
  refine integral_mono_ae hli (hgi.const_mul _) ?_
  have hφ := H.hconc b hb
  filter_upwards [H.pert_ae hC hn ht, hC, H.support hb, H.lcz_sigma_le hC hn ht0 ht hZ]
    with p hp hCp hfp hσZ
  have hK0 : 0 ≤ K := by positivity
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hsI := good_s_mem hpg
    have hcs : M.c + K⁻¹ ≤ s p.1 := hpg.1.2.1
    have hpB : p ∈ B := ⟨hcs, hsI.2⟩
    rw [Set.indicator_of_mem hpB]
    have htan := HolmstromProofs.H79R1.tangent_le hφ.1 hφ.2.1 hφ.2.2 (s p.1) (σ p.1 p.2 - s p.1)
    rw [add_sub_cancel] at htan
    have hτ : |σ p.1 p.2 - s p.1| ≤ K * (|t| * C) := by
      refine hp.2.2.1.trans ?_
      gcongr
    set Dv := deriv (fun w => M.H w b) (s p.1) with hDv
    have hW : (σ p.1 p.2 - s p.1) * Dv ≤ |σ p.1 p.2 - s p.1| * M.coneWeight s Z b p := by
      unfold coneWeight
      split_ifs with hpZ
      · have hneg : σ p.1 p.2 - s p.1 ≤ 0 := by linarith [hσZ hpZ]
        rw [abs_of_nonpos hneg]
        have h1 : -Dv ≤ max (-Dv) 0 := le_max_left _ _
        have h2 : 0 ≤ -(σ p.1 p.2 - s p.1) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
      · rw [← abs_mul]; exact le_abs_self _
    have h1 : M.H (σ p.1 p.2) b - M.H (s p.1) b ≤ K * (|t| * C) * M.coneWeight s Z b p := by
      have h3 : |σ p.1 p.2 - s p.1| * M.coneWeight s Z b p ≤
          K * (|t| * C) * M.coneWeight s Z b p :=
        mul_le_mul_of_nonneg_right hτ (M.coneWeight_nonneg s Z b p)
      linarith
    calc (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b
        ≤ K * (|t| * C) * M.coneWeight s Z b p * M.f p.1 p.2 b :=
          mul_le_mul_of_nonneg_right h1 hfp.le
      _ = K * (|t| * C) * (M.coneWeight s Z b p * M.f p.1 p.2 b) := by ring
  · rw [hp.2.2.2.2.1 hpg, sub_self, zero_mul]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hCp
    have : 0 ≤ B.indicator (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b) p := by
      by_cases hpB : p ∈ B
      · rw [Set.indicator_of_mem hpB]
        exact mul_nonneg (M.coneWeight_nonneg s Z b p) hfp.le
      · rw [Set.indicator_of_notMem hpB]
    positivity

/-- One-sided far-action exclusion for a direction with `η ≤ 0` on `Z`, under
`ConeTemptationBounded`. Structure of `lci_far_excluded`. -/
lemma lcz_far_excluded {Z : Set (ℝ × Y)} (hCT : M.ConeTemptationBounded s a Z)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (hZ : ∀ᵐ p ∂M.ν, p ∈ Z → η p ≤ 0) : lcFarExclPos M s a η := by
  intro ρ hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨L, hL⟩ := hCT K⁻¹ (M.d + K) ρ (by positivity) hρ
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + K * C * L' + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  refine ⟨min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q)), by positivity,
    fun t ht0 ht' b hb hab => ?_⟩
  have ht : |t| ≤ min (K⁻¹ ^ 2 / 2 / (C + 1)) (δ₀ / (2 * Q)) := by
    rw [abs_of_nonneg ht0]; exact ht'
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
    have hΔ := H.lcz_delta_le hηm hC hn ht0 ht1 hZ hb hgi
    have h3 : K * (|t| * C) * ∫ p, {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)}.indicator
        (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b) p ∂M.ν ≤
        K * (|t| * C) * L' := by
      have : 0 ≤ K * (|t| * C) := by positivity
      exact mul_le_mul_of_nonneg_left (hgL.trans (le_max_left _ _)) this
    have h4 : K * (|t| * C) * L' + C * |t| ≤ Q * |t| := by
      have : K * (|t| * C) * L' = K * C * L' * |t| := by ring
      rw [this]; nlinarith [abs_nonneg C']
    linarith

/-- Domination from a cone direction (case A with `η ≤ 0` on `Z`) under
`ConeTemptationBounded`. -/
lemma lcz_dominates_caseA (hRE : auxR1RouteE M s a) (hRI : auxR1RouteI M s a)
    {Z : Set (ℝ × Y)} (hCT : M.ConeTemptationBounded s a Z) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (hZ : ∀ᵐ p ∂M.ν, p ∈ Z → η p ≤ 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 0)
    (h3 : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  H.lc_dominates_caseA' hRE hRI (H.lcz_far_excluded hCT hηm hC0 hC hn hZ) hηm hC0 hC hn h1 h2 h3

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
