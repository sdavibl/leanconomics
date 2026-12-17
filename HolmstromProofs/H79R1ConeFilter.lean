/-
`H79-R1` — the sets with bounded cone temptation form a filter that misses `∅`.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 16.7.

The weight `coneWeight s Z b` is `max(−∂H/∂w, 0)` on `Z` and `|∂H/∂w|` off `Z`. It decreases
when `Z` grows and `w_{Z₁ ∩ Z₂} ≤ w_{Z₁} + w_{Z₂}`. So the measurable `Z` with
`ConeTemptationBounded` are closed upwards and under finite intersections, and
`ConeTemptationBounded ∅` is `IntegratedTemptationBounded`. In the residual
`gap_noConeFirstBest` (where `IntegratedTemptationBounded` fails) this family is a proper filter.
-/
import HolmstromProofs.H79R1ConeC

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- The cone weight decreases when `Z` grows. -/
lemma coneWeight_anti (M : GeneralSignalModel Y) (s : ℝ → ℝ) {Z Z' : Set (ℝ × Y)}
    (hZ : Z ⊆ Z') (b : ℝ) (p : ℝ × Y) : M.coneWeight s Z' b p ≤ M.coneWeight s Z b p := by
  unfold coneWeight
  by_cases h' : p ∈ Z'
  · rw [if_pos h']
    by_cases h : p ∈ Z
    · rw [if_pos h]
    · rw [if_neg h]; exact max_le (neg_le_abs _) (abs_nonneg _)
  · have h : p ∉ Z := fun h => h' (hZ h)
    rw [if_neg h', if_neg h]

/-- The cone weight of an intersection is at most the sum of the weights. -/
lemma coneWeight_inter_le (M : GeneralSignalModel Y) (s : ℝ → ℝ) (Z₁ Z₂ : Set (ℝ × Y))
    (b : ℝ) (p : ℝ × Y) :
    M.coneWeight s (Z₁ ∩ Z₂) b p ≤ M.coneWeight s Z₁ b p + M.coneWeight s Z₂ b p := by
  have h1 := M.coneWeight_nonneg s Z₁ b p
  have h2 := M.coneWeight_nonneg s Z₂ b p
  have hm := le_max_right (-deriv (fun w => M.H w b) (s p.1)) 0
  have hin : ∀ {Z : Set (ℝ × Y)}, p ∈ Z →
      M.coneWeight s Z b p = max (-deriv (fun w => M.H w b) (s p.1)) 0 := fun h => by
    unfold coneWeight; rw [if_pos h]
  have hout : ∀ {Z : Set (ℝ × Y)}, p ∉ Z →
      M.coneWeight s Z b p = |deriv (fun w => M.H w b) (s p.1)| := fun h => by
    unfold coneWeight; rw [if_neg h]
  by_cases hp1 : p ∈ Z₁
  · by_cases hp2 : p ∈ Z₂
    · rw [hin (show p ∈ Z₁ ∩ Z₂ from ⟨hp1, hp2⟩), hin hp1, hin hp2]
      linarith
    · rw [hout (show p ∉ Z₁ ∩ Z₂ from fun h => hp2 h.2), hin hp1, hout hp2]
      linarith
  · rw [hout (show p ∉ Z₁ ∩ Z₂ from fun h => hp1 h.1), hout hp1]
    linarith

/-- With `Z = ∅` the cone weight is `|∂H/∂w|`. -/
lemma coneWeight_empty (M : GeneralSignalModel Y) (s : ℝ → ℝ) (b : ℝ) (p : ℝ × Y) :
    M.coneWeight s ∅ b p = |deriv (fun w => M.H w b) (s p.1)| := by
  unfold coneWeight; rw [if_neg (Set.notMem_empty p)]

/-- `ConeTemptationBounded` with `Z = ∅` is `IntegratedTemptationBounded`. -/
lemma coneTemptationBounded_empty_iff (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) :
    M.ConeTemptationBounded s a ∅ ↔ M.IntegratedTemptationBounded s a := by
  unfold ConeTemptationBounded IntegratedTemptationBounded
  simp only [coneWeight_empty]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- The integrand of `ConeTemptationBounded` is a.e. strongly measurable. -/
lemma cone_integrand_aesm {Z : Set (ℝ × Y)} (hZm : MeasurableSet Z) {b : ℝ} (hb : b ∈ M.A)
    (γ m : ℝ) :
    AEStronglyMeasurable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
      (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b)) M.ν := by
  classical
  have hD := H.aemeas_Hw hb H.hsm
  have e : (fun p => M.coneWeight s Z b p) =
      Z.indicator (fun p => max (-deriv (fun w => M.H w b) (s p.1)) 0) +
      Zᶜ.indicator (fun p => |deriv (fun w => M.H w b) (s p.1)|) := by
    funext p
    simp only [Pi.add_apply]
    unfold coneWeight
    by_cases hp : p ∈ Z
    · rw [if_pos hp, Set.indicator_of_mem hp,
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hp), add_zero]
    · rw [if_neg hp, Set.indicator_of_notMem hp,
        Set.indicator_of_mem (show p ∈ Zᶜ from hp), zero_add]
  have hw : AEMeasurable (fun p => M.coneWeight s Z b p) M.ν := by
    rw [e]
    exact ((hD.neg.max aemeasurable_const).indicator hZm).add
      ((continuous_abs.measurable.comp_aemeasurable hD).indicator hZm.compl)
  have hf : AEMeasurable (fun p : ℝ × Y => M.f p.1 p.2 b) M.ν := (H.hdens b hb).1.aemeasurable
  have hB : NullMeasurableSet {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m} M.ν :=
    H.hsm.nullMeasurable measurableSet_Icc
  exact ((hw.mul hf).indicator₀ hB).aestronglyMeasurable

/-- **Upward closed.** If `Z ⊆ Z'` and `Z` has bounded cone temptation, so does `Z'`. -/
lemma coneTemptationBounded_mono {Z Z' : Set (ℝ × Y)} (hZZ : Z ⊆ Z') (hZ'm : MeasurableSet Z')
    (hZ : M.ConeTemptationBounded s a Z) : M.ConeTemptationBounded s a Z' := by
  intro γ m ρ hγ hρ
  obtain ⟨L, hL⟩ := hZ γ m ρ hγ hρ
  refine ⟨L, fun b hb hab => ?_⟩
  obtain ⟨hi, hle⟩ := hL b hb hab
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m} with hB
  have hpt : ∀ᵐ p ∂M.ν, 0 ≤ B.indicator (fun p => M.coneWeight s Z' b p * M.f p.1 p.2 b) p ∧
      B.indicator (fun p => M.coneWeight s Z' b p * M.f p.1 p.2 b) p ≤
        B.indicator (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b) p := by
    filter_upwards [H.support hb] with p hfp
    by_cases hpB : p ∈ B
    · rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hpB]
      exact ⟨mul_nonneg (M.coneWeight_nonneg s Z' b p) hfp.le,
        mul_le_mul_of_nonneg_right (M.coneWeight_anti s hZZ b p) hfp.le⟩
    · rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hpB]; exact ⟨le_rfl, le_rfl⟩
  have hi' : Integrable (B.indicator (fun p => M.coneWeight s Z' b p * M.f p.1 p.2 b)) M.ν := by
    refine hi.mono' (H.cone_integrand_aesm hZ'm hb γ m) ?_
    filter_upwards [hpt] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2
  exact ⟨hi', (integral_mono_ae hi' hi (hpt.mono fun p hp => hp.2)).trans hle⟩

/-- **Closed under intersections.** -/
lemma coneTemptationBounded_inter {Z₁ Z₂ : Set (ℝ × Y)} (hZ₁m : MeasurableSet Z₁)
    (hZ₂m : MeasurableSet Z₂) (h₁ : M.ConeTemptationBounded s a Z₁)
    (h₂ : M.ConeTemptationBounded s a Z₂) : M.ConeTemptationBounded s a (Z₁ ∩ Z₂) := by
  intro γ m ρ hγ hρ
  obtain ⟨L₁, hL₁⟩ := h₁ γ m ρ hγ hρ
  obtain ⟨L₂, hL₂⟩ := h₂ γ m ρ hγ hρ
  refine ⟨L₁ + L₂, fun b hb hab => ?_⟩
  obtain ⟨hi₁, hle₁⟩ := hL₁ b hb hab
  obtain ⟨hi₂, hle₂⟩ := hL₂ b hb hab
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m} with hB
  have hpt : ∀ᵐ p ∂M.ν,
      0 ≤ B.indicator (fun p => M.coneWeight s (Z₁ ∩ Z₂) b p * M.f p.1 p.2 b) p ∧
      B.indicator (fun p => M.coneWeight s (Z₁ ∩ Z₂) b p * M.f p.1 p.2 b) p ≤
        B.indicator (fun p => M.coneWeight s Z₁ b p * M.f p.1 p.2 b) p +
        B.indicator (fun p => M.coneWeight s Z₂ b p * M.f p.1 p.2 b) p := by
    filter_upwards [H.support hb] with p hfp
    by_cases hpB : p ∈ B
    · rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hpB, Set.indicator_of_mem hpB]
      refine ⟨mul_nonneg (M.coneWeight_nonneg s _ b p) hfp.le, ?_⟩
      have := mul_le_mul_of_nonneg_right (M.coneWeight_inter_le s Z₁ Z₂ b p) hfp.le
      linarith
    · rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hpB,
        Set.indicator_of_notMem hpB]
      exact ⟨le_rfl, by norm_num⟩
  have hsum := hi₁.add hi₂
  have hi : Integrable
      (B.indicator (fun p => M.coneWeight s (Z₁ ∩ Z₂) b p * M.f p.1 p.2 b)) M.ν := by
    refine hsum.mono' (H.cone_integrand_aesm (hZ₁m.inter hZ₂m) hb γ m) ?_
    filter_upwards [hpt] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2
  refine ⟨hi, ?_⟩
  have := integral_mono_ae hi hsum (hpt.mono fun p hp => hp.2)
  rw [integral_add' hi₁ hi₂] at this
  linarith

/-- **The residual, sharpened.** Under the hypotheses of `noCone_score`, the score at `a` is a
function of `x` off `Z₁ ∩ Z₂` (that is, on `Z₁ᶜ ∪ Z₂ᶜ`) for any two measurable sets with bounded
cone temptation, and `∅` never has bounded cone temptation. -/
lemma noCone_score_inter (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a) (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
    {Z₁ Z₂ : Set (ℝ × Y)} (hZ₁m : MeasurableSet Z₁) (hZ₂m : MeasurableSet Z₂)
    (h₁ : M.ConeTemptationBounded s a Z₁) (h₂ : M.ConeTemptationBounded s a Z₂) :
    ¬ M.ConeTemptationBounded s a ∅ ∧
    ∃ φ : ℝ → ℝ, ∀ᵐ p ∂M.ν, p ∉ Z₁ ∩ Z₂ → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a :=
  ⟨fun h => hIT ((M.coneTemptationBounded_empty_iff s a).1 h),
    H.noCone_score hCD hFB hR0 (hZ₁m.inter hZ₂m) (H.coneTemptationBounded_inter hZ₁m hZ₂m h₁ h₂)⟩

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
