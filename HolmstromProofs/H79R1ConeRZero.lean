/-
`H79-R1` — the subcase `R = 0` of the cone residual, under a cover by the cone filter.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 16.15.

With `R = ∫ G(x − s)·f_a = 0`, the case "first-best sharing off a usable `Z`"
(`ConeFirstBestAvailable`) cannot be used, since it needs the principal to gain from moving the
action (`R ≠ 0`). Each measurable `Z` with bounded cone temptation then gives **one of two**
facts off `Z` (`noCone_score_or_firstBest`): the score at `a` is a function of `x`, or the
marginal rate of substitution is a constant `α` (with `Zᶜ` not null).

Along a decreasing cover `W_n` (partial intersections of a cover) the score case passes from `W_n`
to every `W_m` with `m ≤ n`. So either the score case holds at every `n`, which gives `Eq16At a`
against `no16` (as in `H79R1ConeCover.lean`), or the first-best case holds from some `N` on. All
the constants agree with the first one (the complements grow and are not null), and the
complements cover almost everything: `mrs ≡ α` almost everywhere, which is global Borch. The
reference's `R_pos` (the argument of Proposition 1) then gives `R > 0`, against `R = 0`.

So the cover closes the subcase `R = 0` too, and `ConeFilterCovers` closes the whole residual of
`gap_noConeFirstBest`, whatever the sign of `R` (`false_of_coneFilterCovers_all`).
-/
import HolmstromProofs.H79R1ConeCover

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- **The residual without the sign of `R`.** If no cone direction is usable, every measurable
`Z` with bounded cone temptation gives, off `Z`, a score at `a` that is a function of `x`, or a
constant marginal rate of substitution `α` with `Zᶜ` not null. Unlike `noCone_score`, this does
not use `¬ ConeFirstBestAvailable` nor `R ≠ 0`. -/
lemma noCone_score_or_firstBest (hCD : ¬ M.ConeDirectionAvailable s a)
    {Z : Set (ℝ × Y)} (hZm : MeasurableSet Z) (hCT : M.ConeTemptationBounded s a Z) :
    (∃ φ : ℝ → ℝ, ∀ᵐ p ∂M.ν, p ∉ Z → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a) ∨
    (∃ α : ℝ, (¬ ∀ᵐ p ∂M.ν, p ∈ Z) ∧
      ∀ᵐ p ∂M.ν, p ∉ Z → SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) := by
  by_cases hw₂Z : ∀ᵐ p ∂M.ν, p ∉ Z →
      M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a = 0
  · left
    refine ⟨fun x => -auxR1Kappa M s a x, ?_⟩
    filter_upwards [hw₂Z] with p hp hpZ
    have := hp hpZ
    linarith
  rcases H.noConeDirection_cases hCD hZm hCT hw₂Z with hφ | ⟨α, -, hα, -⟩
  · exact Or.inl hφ
  · exact Or.inr ⟨α, fun h => hw₂Z (h.mono fun p hp hpZ => absurd hp hpZ), hα⟩

/-- **The subcase `R = 0` closes under a cover.** With no usable cone direction, `R = 0` and an
enumerable cover by the cone filter: either the score at `a` is a function of `x` off every partial
intersection, which gives `Eq16At a` against `no16`, or from some index on the sharing is first
best off the partial intersections, with one common constant; then `mrs ≡ α` almost everywhere
and the reference's `R_pos` (Proposition 1) gives `R > 0`. -/
lemma false_of_coneFilterCovers_of_RZero (hCD : ¬ M.ConeDirectionAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν = 0)
    (hcov : M.ConeFilterCovers s a) : False := by
  obtain ⟨Z, hZm, hCT, hnull⟩ := hcov
  set W : ℕ → Set (ℝ × Y) := coneAccInter Z with hWdef
  have hWmem := H.coneAccInter_mem hZm hCT
  have hWa : Antitone W := coneAccInter_antitone Z
  have hWnull : M.ν (⋂ n, W n) = 0 :=
    measure_mono_null (iInter_mono fun n => coneAccInter_subset Z n) hnull
  have hout : ∀ᵐ p ∂M.ν, p ∉ ⋂ n, W n := by
    rw [ae_iff]
    exact measure_mono_null (fun p hp => not_not.1 hp) hWnull
  by_cases hsc : ∀ n, ∃ φ : ℝ → ℝ,
      ∀ᵐ p ∂M.ν, p ∉ W n → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a
  · exact H.no16 (H.eq16At_of_antitone_scores hWa hWnull hsc)
  obtain ⟨N, hN⟩ := not_forall.1 hsc
  -- the score case fails from `N` on
  have hnosc : ∀ n, ¬ ∃ φ : ℝ → ℝ,
      ∀ᵐ p ∂M.ν, p ∉ W (n + N) → M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a := by
    rintro n ⟨φ, hφ⟩
    apply hN
    refine ⟨φ, ?_⟩
    filter_upwards [hφ] with p hp hpW
    exact hp (fun h => hpW (hWa (Nat.le_add_left N n) h))
  have hfb : ∀ n, ∃ α : ℝ, (¬ ∀ᵐ p ∂M.ν, p ∈ W (n + N)) ∧
      ∀ᵐ p ∂M.ν, p ∉ W (n + N) → SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α :=
    fun n => (H.noCone_score_or_firstBest hCD (hWmem (n + N)).1 (hWmem (n + N)).2).resolve_left
      (hnosc n)
  obtain ⟨α, hα0, hα⟩ := hfb 0
  -- all the constants are `α`
  have hαall : ∀ n, ∀ᵐ p ∂M.ν, p ∉ W (n + N) →
      SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α := by
    intro n
    obtain ⟨β, -, hβ⟩ := hfb n
    have hβα : β = α := by
      by_contra hne
      apply hα0
      filter_upwards [hα, hβ] with p hp hq
      by_contra hpW
      have hpW' : p ∉ W (n + N) := fun h => hpW (hWa (by omega : 0 + N ≤ n + N) h)
      exact hne ((hq hpW').symm.trans (hp hpW))
    rw [← hβα]
    exact hβ
  -- global Borch
  have hglob : ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α := by
    filter_upwards [ae_all_iff.2 hαall, hout] with p hp hpo
    obtain ⟨n₀, hn₀⟩ : ∃ n, p ∉ W n := by
      by_contra h
      push Not at h
      exact hpo (mem_iInter.2 h)
    exact hp n₀ (fun h => hn₀ (hWa (Nat.le_add_right n₀ N) h))
  have hRpos := (H.R_pos hglob).2
  rw [hR0] at hRpos
  exact lt_irrefl 0 hRpos

/-- **A cover closes the whole residual of `gap_noConeFirstBest`**, whatever the sign of `R`:
with `R = 0` by `false_of_coneFilterCovers_of_RZero`, with `R ≠ 0` by
`false_of_coneFilterCovers`. -/
lemma false_of_coneFilterCovers_all (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a) (hcov : M.ConeFilterCovers s a) : False := by
  by_cases hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν = 0
  · exact H.false_of_coneFilterCovers_of_RZero hCD hR0 hcov
  · exact H.false_of_coneFilterCovers hCD hFB hR0 hcov

/-- **The majorant condition closes the whole residual of `gap_noConeFirstBest`**, with no
hypothesis on `R`. -/
lemma false_of_majorant_all (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hmono : ∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w)
    (hM : M.TemptationRatioMajorized s a) : False :=
  H.false_of_coneFilterCovers_all hCD hFB
    (H.coneFilterCovers_of_majorant (M.coneTemptationBounded_univ_of_mono s a hmono) hM)

end AuxR1Setup

end GeneralSignalModel

end Papers.Holmstrom1979
