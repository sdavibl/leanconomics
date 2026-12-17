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

/-- **Sufficient condition for a cover.** The temptation ratio `|∂H/∂w(s, b)|·f_b / f_a` at the
high actions `b > a` has a measurable majorant `K` (for each `b`, almost everywhere). This is
"`sup_{b > a} |∂H/∂w(s, b)|·f_b / f_a < ∞` almost everywhere" stated so as not to require the
measurability of the supremum. -/
def TemptationRatioMajorized (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ K : ℝ × Y → ℝ, Measurable K ∧ ∀ b ∈ M.A, a < b → ∀ᵐ p ∂M.ν,
    |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b ≤ K p * M.f p.1 p.2 a

/-- With a nondecreasing utility in the wage at the high actions, the whole space has bounded
cone temptation: there the cone weight `max(−∂H/∂w, 0)` vanishes. -/
lemma coneTemptationBounded_univ_of_mono (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ)
    (hmono : ∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) :
    M.ConeTemptationBounded s a univ := by
  intro γ m ρ hγ hρ
  refine ⟨0, fun b hb hab => ?_⟩
  have h0 : ∀ p, M.coneWeight s univ b p = 0 := fun p => by
    unfold coneWeight
    rw [if_pos (mem_univ p)]
    exact max_eq_right (by linarith [hmono b hb (by linarith) (s p.1)])
  have e : {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
      (fun p => M.coneWeight s univ b p * M.f p.1 p.2 b) = fun _ => 0 := by
    funext p
    simp [h0]
  rw [e]
  exact ⟨integrable_zero _ _ _, by simp⟩

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- Where the majorant is at most `n`, the cone temptation adds at most `n·∫ f_a = n`: so
`{n < K}` has bounded cone temptation as soon as the whole space has. -/
lemma coneTemptationBounded_of_majorant (hU : M.ConeTemptationBounded s a univ)
    {K : ℝ × Y → ℝ} (hKm : Measurable K)
    (hK : ∀ b ∈ M.A, a < b → ∀ᵐ p ∂M.ν,
      |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b ≤ K p * M.f p.1 p.2 a)
    (n : ℝ) (hn : 0 ≤ n) : M.ConeTemptationBounded s a {p | n < K p} := by
  have hZm : MeasurableSet {p : ℝ × Y | n < K p} := measurableSet_lt measurable_const hKm
  intro γ m ρ hγ hρ
  obtain ⟨L, hL⟩ := hU γ m ρ hγ hρ
  refine ⟨L + n, fun b hb hab => ?_⟩
  obtain ⟨hi, hle⟩ := hL b hb hab
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m} with hB
  set Z : Set (ℝ × Y) := {p : ℝ × Y | n < K p} with hZ
  have hfa : Integrable (fun p : ℝ × Y => M.f p.1 p.2 a) M.ν := (H.hdens a H.haA).1
  have hpt : ∀ᵐ p ∂M.ν, 0 ≤ B.indicator (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b) p ∧
      B.indicator (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b) p ≤
        B.indicator (fun p => M.coneWeight s univ b p * M.f p.1 p.2 b) p +
          n * M.f p.1 p.2 a := by
    filter_upwards [H.support hb, H.support H.haA, hK b hb (by linarith)] with p hfp hfap hKp
    have hna := mul_nonneg hn hfap.le
    have hcw : M.coneWeight s Z b p * M.f p.1 p.2 b ≤
        M.coneWeight s univ b p * M.f p.1 p.2 b + n * M.f p.1 p.2 a := by
      unfold coneWeight
      rw [if_pos (mem_univ p)]
      by_cases hpZ : p ∈ Z
      · rw [if_pos hpZ]
        linarith
      · rw [if_neg hpZ]
        have hKn : K p ≤ n := le_of_not_gt fun h => hpZ h
        have h1 : K p * M.f p.1 p.2 a ≤ n * M.f p.1 p.2 a :=
          mul_le_mul_of_nonneg_right hKn hfap.le
        have h2 := mul_nonneg (le_max_right (-deriv (fun w => M.H w b) (s p.1)) 0) hfp.le
        linarith
    by_cases hpB : p ∈ B
    · rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hpB]
      exact ⟨mul_nonneg (M.coneWeight_nonneg s Z b p) hfp.le, hcw⟩
    · rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hpB]
      exact ⟨le_rfl, by linarith⟩
  have hbd := hi.add (hfa.const_mul n)
  have hi' : Integrable (B.indicator (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b)) M.ν := by
    refine hbd.mono' (H.cone_integrand_aesm hZm hb γ m) ?_
    filter_upwards [hpt] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  refine ⟨hi', ?_⟩
  calc ∫ p, B.indicator (fun p => M.coneWeight s Z b p * M.f p.1 p.2 b) p ∂M.ν
      ≤ ∫ p, (B.indicator (fun p => M.coneWeight s univ b p * M.f p.1 p.2 b) p +
          n * M.f p.1 p.2 a) ∂M.ν := integral_mono_ae hi' hbd (hpt.mono fun p hp => hp.2)
    _ = ∫ p, B.indicator (fun p => M.coneWeight s univ b p * M.f p.1 p.2 b) p ∂M.ν +
          n * ∫ p, M.f p.1 p.2 a ∂M.ν := by
        rw [integral_add hi (hfa.const_mul n), integral_const_mul]
    _ ≤ L + n := by
        rw [(H.hdens a H.haA).2]
        linarith

/-- **The sufficient condition gives a cover.** If the whole space has bounded cone temptation
and the temptation ratio has a measurable majorant `K`, the sets `{n < K}`, `n ∈ ℕ`, have bounded
cone temptation and an empty intersection. -/
lemma coneFilterCovers_of_majorant (hU : M.ConeTemptationBounded s a univ)
    (hM : M.TemptationRatioMajorized s a) : M.ConeFilterCovers s a := by
  obtain ⟨K, hKm, hK⟩ := hM
  refine ⟨fun n : ℕ => {p | (n : ℝ) < K p}, fun n => measurableSet_lt measurable_const hKm,
    fun n => H.coneTemptationBounded_of_majorant hU hKm hK (n : ℝ) (Nat.cast_nonneg n), ?_⟩
  have e : (⋂ n : ℕ, {p : ℝ × Y | (n : ℝ) < K p}) = ∅ := by
    ext p
    simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge (K p)
  rw [e, measure_empty]

/-- The partial intersections stay measurable and keep bounded cone temptation. -/
lemma coneAccInter_mem {Z : ℕ → Set (ℝ × Y)} (hZm : ∀ n, MeasurableSet (Z n))
    (hCT : ∀ n, M.ConeTemptationBounded s a (Z n)) (n : ℕ) :
    MeasurableSet (coneAccInter Z n) ∧ M.ConeTemptationBounded s a (coneAccInter Z n) := by
  induction n with
  | zero => exact ⟨hZm 0, hCT 0⟩
  | succ n ih =>
    exact ⟨ih.1.inter (hZm (n + 1)),
      H.coneTemptationBounded_inter ih.1 (hZm (n + 1)) ih.2 (hCT (n + 1))⟩

/-- **Gluing along a decreasing sequence.** If `W_n` decreases, has a `ν`-null intersection, and
off each `W_n` the score at `a` is a function of `x` alone, then `Eq16At a`: almost every point
lies off `W_n` from some index on, where the functions agree with `f_a / f`. -/
lemma eq16At_of_antitone_scores {W : ℕ → Set (ℝ × Y)} (hW : Antitone W)
    (hnull : M.ν (⋂ n, W n) = 0)
    (hsc : ∀ n, ∃ φ : ℝ → ℝ, ∀ᵐ p ∂M.ν, p ∉ W n → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a) :
    M.Eq16At a := by
  choose φ hφ using hsc
  have hall : ∀ᵐ p ∂M.ν, ∀ n, p ∉ W n → M.fa p.1 p.2 a = φ n p.1 * M.f p.1 p.2 a :=
    ae_all_iff.2 hφ
  have hout : ∀ᵐ p ∂M.ν, p ∉ ⋂ n, W n := by
    rw [ae_iff]
    exact measure_mono_null (fun p hp => not_not.1 hp) hnull
  refine ⟨fun x => limUnder atTop (fun n => φ n x), ?_⟩
  filter_upwards [hall, hout, H.support H.haA] with p hp hpo hfp
  obtain ⟨n₀, hn₀⟩ : ∃ n, p ∉ W n := by
    by_contra h
    push Not at h
    exact hpo (mem_iInter.2 h)
  have heq : ∀ m, n₀ ≤ m → φ m p.1 = M.fa p.1 p.2 a / M.f p.1 p.2 a := by
    intro m hm
    have hnm : p ∉ W m := fun h => hn₀ (hW hm h)
    rw [hp m hnm, mul_div_assoc, div_self hfp.ne', mul_one]
  have hlim : Tendsto (fun m => φ m p.1) atTop (𝓝 (M.fa p.1 p.2 a / M.f p.1 p.2 a)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n₀, fun m hm => (heq m hm).symm⟩)
  exact hlim.limUnder_eq.symm

/-- **Gluing.** In the residual of `gap_noConeFirstBest` with `R ≠ 0`, an enumerable cover by the
cone filter makes the score at `a` a function of `x` alone almost everywhere: `Eq16At a`. -/
lemma eq16At_of_coneFilterCovers (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
    (hcov : M.ConeFilterCovers s a) : M.Eq16At a := by
  obtain ⟨Z, hZm, hCT, hnull⟩ := hcov
  have hWmem := H.coneAccInter_mem hZm hCT
  exact H.eq16At_of_antitone_scores (coneAccInter_antitone Z)
    (measure_mono_null (iInter_mono fun n => coneAccInter_subset Z n) hnull)
    (fun n => H.noCone_score hCD hFB hR0 (hWmem n).1 (hWmem n).2)

/-- **The score branch closes under a cover.** In the residual of `gap_noConeFirstBest` with
`R ≠ 0`, an enumerable cover by the cone filter contradicts `no16` (informativeness with the
footnote-21 class). -/
lemma false_of_coneFilterCovers (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
    (hcov : M.ConeFilterCovers s a) : False :=
  H.no16 (H.eq16At_of_coneFilterCovers hCD hFB hR0 hcov)

/-- **Closing the no-cover branch under the sufficient condition.** With a nondecreasing utility
in the wage at the high actions and a measurable majorant of the temptation ratio, the residual
of `gap_noConeFirstBest` with `R ≠ 0` is contradictory. -/
lemma false_of_majorant (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
    (hmono : ∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w)
    (hM : M.TemptationRatioMajorized s a) : False :=
  H.false_of_coneFilterCovers hCD hFB hR0
    (H.coneFilterCovers_of_majorant (M.coneTemptationBounded_univ_of_mono s a hmono) hM)

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
