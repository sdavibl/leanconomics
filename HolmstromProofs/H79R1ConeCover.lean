/-
`H79-R1` — gluing: an enumerable cover by the cone filter closes the score branch of
`gap_noConeFirstBest`.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 16.10.

In the residual with `R ≠ 0`, `noCone_score` gives, for each measurable `Z` with bounded cone
temptation, a function `φ` of `x` alone with `f_a = φ(x)·f` almost everywhere off `Z`. If a
sequence `Z_n` of such sets has a `ν`-null intersection, the partial intersections decrease, the
functions `φ_n` agree with the score from some index on at almost every point, and their limit
`ψ` satisfies `f_a / f = ψ(x)` almost everywhere: `Eq16At a`. The reference derives `¬ Eq16At a`
from informativeness and the footnote-21 class (`AuxR1Setup.no16`), hence a contradiction.
-/
import HolmstromProofs.H79R1ConeFilter

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

/-- Partial intersections `Z 0 ∩ ⋯ ∩ Z n`. -/
def coneAccInter {α : Type*} (Z : ℕ → Set α) : ℕ → Set α
  | 0 => Z 0
  | n + 1 => coneAccInter Z n ∩ Z (n + 1)

lemma coneAccInter_subset {α : Type*} (Z : ℕ → Set α) (n : ℕ) : coneAccInter Z n ⊆ Z n := by
  cases n with
  | zero => exact subset_rfl
  | succ n => exact inter_subset_right

lemma coneAccInter_antitone {α : Type*} (Z : ℕ → Set α) : Antitone (coneAccInter Z) :=
  antitone_nat_of_succ_le fun _ => inter_subset_left

variable {Y : Type*} [MeasurableSpace Y]

/-- The cone filter **covers** the space: some sequence of measurable sets with bounded cone
temptation has a `ν`-null intersection (equivalently, the complements, on which the cone gives no
constraint beyond a sign, cover `ν`-almost everything). -/
def ConeFilterCovers (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ Z : ℕ → Set (ℝ × Y), (∀ n, MeasurableSet (Z n)) ∧
    (∀ n, M.ConeTemptationBounded s a (Z n)) ∧ M.ν (⋂ n, Z n) = 0

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- The partial intersections stay measurable and keep bounded cone temptation. -/
lemma coneAccInter_mem {Z : ℕ → Set (ℝ × Y)} (hZm : ∀ n, MeasurableSet (Z n))
    (hCT : ∀ n, M.ConeTemptationBounded s a (Z n)) (n : ℕ) :
    MeasurableSet (coneAccInter Z n) ∧ M.ConeTemptationBounded s a (coneAccInter Z n) := by
  induction n with
  | zero => exact ⟨hZm 0, hCT 0⟩
  | succ n ih =>
    exact ⟨ih.1.inter (hZm (n + 1)),
      H.coneTemptationBounded_inter ih.1 (hZm (n + 1)) ih.2 (hCT (n + 1))⟩

/-- **Gluing.** In the residual of `gap_noConeFirstBest` with `R ≠ 0`, an enumerable cover by the
cone filter makes the score at `a` a function of `x` alone almost everywhere: `Eq16At a`. -/
lemma eq16At_of_coneFilterCovers (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
    (hcov : M.ConeFilterCovers s a) : M.Eq16At a := by
  obtain ⟨Z, hZm, hCT, hnull⟩ := hcov
  set W : ℕ → Set (ℝ × Y) := coneAccInter Z with hW
  have hWmem := H.coneAccInter_mem hZm hCT
  have hex : ∀ n, ∃ φ : ℝ → ℝ, ∀ᵐ p ∂M.ν, p ∉ W n → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a :=
    fun n => H.noCone_score hCD hFB hR0 (hWmem n).1 (hWmem n).2
  choose φ hφ using hex
  have hall : ∀ᵐ p ∂M.ν, ∀ n, p ∉ W n → M.fa p.1 p.2 a = φ n p.1 * M.f p.1 p.2 a :=
    ae_all_iff.2 hφ
  have hWnull : M.ν (⋂ n, W n) = 0 :=
    measure_mono_null (iInter_mono fun n => coneAccInter_subset Z n) hnull
  have hout : ∀ᵐ p ∂M.ν, p ∉ ⋂ n, W n := by
    rw [ae_iff]
    exact measure_mono_null (fun p hp => not_not.1 hp) hWnull
  refine ⟨fun x => limUnder atTop (fun n => φ n x), ?_⟩
  filter_upwards [hall, hout, H.support H.haA] with p hp hpo hfp
  obtain ⟨n₀, hn₀⟩ : ∃ n, p ∉ W n := by
    by_contra h
    push Not at h
    exact hpo (mem_iInter.2 h)
  have heq : ∀ m, n₀ ≤ m → φ m p.1 = M.fa p.1 p.2 a / M.f p.1 p.2 a := by
    intro m hm
    have hnm : p ∉ W m := fun h => hn₀ (coneAccInter_antitone Z hm h)
    rw [hp m hnm, mul_div_assoc, div_self hfp.ne', mul_one]
  have hlim : Tendsto (fun m => φ m p.1) atTop (𝓝 (M.fa p.1 p.2 a / M.f p.1 p.2 a)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n₀, fun m hm => (heq m hm).symm⟩)
  exact hlim.limUnder_eq.symm

/-- **The score branch closes under a cover.** In the residual of `gap_noConeFirstBest` with
`R ≠ 0`, an enumerable cover by the cone filter contradicts `no16` (informativeness with the
footnote-21 class). -/
lemma false_of_coneFilterCovers (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
    (hcov : M.ConeFilterCovers s a) : False :=
  H.no16 (H.eq16At_of_coneFilterCovers hCD hFB hR0 hcov)

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
