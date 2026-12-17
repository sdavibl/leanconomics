/-
`H79-R1` — a cone trichotomy (abstract part).

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 16.

The reference's trichotomy (`aux_r1_trichotomy`) works with a **linear** space of perturbation
directions `η`. To keep the far actions out of reach when the pay of some states sits just below
the cliff, we want directions that only **lower** the pay there: `η ≤ 0` on a set `Z`. These form a
convex cone `K`, not a subspace.

The three functionals of the trichotomy (`ℓ₁`: the agent's utility at `a`, `ℓ₂`: the first-order
incentive condition, `ℓ₃`: the principal's cost) map `K` into `ℝ³`, so the question is
finite-dimensional: Hahn–Banach in `ℝ²` is enough, with no duality in `L¹/L^∞`.

`cone_alternative`: either some direction of the cone improves the contract (`ℓ₁ > 0`, `ℓ₂ = 0`,
`ℓ₃ < 0`), or there are multipliers `ψ₁ ≤ 0 ≤ ψ₃`, not both zero, and `ψ₂` with
`ψ₁ℓ₁ + ψ₂ℓ₂ + ψ₃ℓ₃ ≥ 0` on the whole cone (a Farkas certificate). It needs one direction `η₀` of
the lineality space of `K` (`η₀, −η₀ ∈ K`) with `ℓ₂ η₀ = 1`.
-/
import Mathlib

open Set

namespace HolmstromProofs.H79R1

/-- **Cone alternative (Farkas, finite-dimensional image).** `K` is a convex cone of directions,
`ℓ₁, ℓ₂, ℓ₃` are linear, and the lineality space of `K` contains `η₀` with `ℓ₂ η₀ = 1`. Then either
some `η ∈ K` has `ℓ₁ η > 0`, `ℓ₂ η = 0`, `ℓ₃ η < 0`, or there is a certificate
`ψ₁ ≤ 0 ≤ ψ₃`, `(ψ₁, ψ₃) ≠ 0`, `ψ₂` with `0 ≤ ψ₁ ℓ₁ η + ψ₂ ℓ₂ η + ψ₃ ℓ₃ η` for every `η ∈ K`. -/
theorem cone_alternative {T : Type*} [AddCommGroup T] [Module ℝ T] (K : Set T)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    (ℓ₁ ℓ₂ ℓ₃ : T →ₗ[ℝ] ℝ) (η₀ : T) (h₀ : η₀ ∈ K) (h₀' : -η₀ ∈ K) (hℓ₂ : ℓ₂ η₀ = 1) :
    (∃ η ∈ K, 0 < ℓ₁ η ∧ ℓ₂ η = 0 ∧ ℓ₃ η < 0) ∨
    (∃ ψ₁ ψ₂ ψ₃ : ℝ, ψ₁ ≤ 0 ∧ 0 ≤ ψ₃ ∧ (ψ₁ ≠ 0 ∨ ψ₃ ≠ 0) ∧
      ∀ η ∈ K, 0 ≤ ψ₁ * ℓ₁ η + ψ₂ * ℓ₂ η + ψ₃ * ℓ₃ η) := by
  by_cases hA : ∃ η ∈ K, 0 < ℓ₁ η ∧ ℓ₂ η = 0 ∧ ℓ₃ η < 0
  · exact Or.inl hA
  right
  push Not at hA
  set C : Set (ℝ × ℝ) := (fun η => (ℓ₁ η, ℓ₃ η)) '' {η | η ∈ K ∧ ℓ₂ η = 0} with hCdef
  set Q : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.2 < 0} with hQdef
  have h0K : (0 : T) ∈ K := by simpa using hsmul 0 le_rfl η₀ h₀
  have hCconv : Convex ℝ C := by
    rintro _ ⟨x, ⟨hxK, hx2⟩, rfl⟩ _ ⟨y, ⟨hyK, hy2⟩, rfl⟩ a b ha hb _
    refine ⟨a • x + b • y, ⟨hadd _ (hsmul a ha x hxK) _ (hsmul b hb y hyK), ?_⟩, ?_⟩
    · simp [hx2, hy2]
    · ext <;> simp
  have hQconv : Convex ℝ Q := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    show 0 < (a • x + b • y).1 ∧ (a • x + b • y).2 < 0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab
      exact ⟨by linarith, by linarith⟩
    · constructor
      · nlinarith [mul_pos ha' hx1, mul_nonneg hb hy1.le]
      · nlinarith [mul_neg_of_pos_of_neg ha' hx2, mul_nonpos_of_nonneg_of_nonpos hb hy2.le]
  have hQopen : IsOpen Q :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
  have hdisj : Disjoint Q C := by
    rw [Set.disjoint_left]
    rintro q ⟨hq1, hq2⟩ ⟨η, ⟨hηK, hη2⟩, rfl⟩
    exact absurd hq2 (not_lt.2 (hA η hηK hq1 hη2))
  obtain ⟨f, u, hfQ, hfC⟩ := geometric_hahn_banach_open hQconv hQopen hCconv hdisj
  have hu : u ≤ 0 := by
    have := hfC (0, 0) ⟨0, ⟨h0K, map_zero ℓ₂⟩, by simp⟩
    rwa [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero] at this
  set ψ₁ : ℝ := f (1, 0) with hψ₁
  set ψ₃ : ℝ := f (0, 1) with hψ₃
  have hf : ∀ x y : ℝ, f (x, y) = ψ₁ * x + ψ₃ * y := by
    intro x y
    have e : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hQneg : ∀ x y : ℝ, 0 < x → y < 0 → ψ₁ * x + ψ₃ * y < 0 := by
    intro x y hx hy
    have := hfQ (x, y) ⟨hx, hy⟩
    rw [hf] at this
    linarith
  have hCpos : ∀ η ∈ K, ℓ₂ η = 0 → 0 ≤ ψ₁ * ℓ₁ η + ψ₃ * ℓ₃ η := by
    intro η hηK hη2
    by_contra hneg
    push Not at hneg
    set v := ψ₁ * ℓ₁ η + ψ₃ * ℓ₃ η with hv
    set r : ℝ := (u - 1) / v with hr
    have hrpos : 0 < r := div_pos_of_neg_of_neg (by linarith) hneg
    have hmem : (ℓ₁ (r • η), ℓ₃ (r • η)) ∈ C :=
      ⟨r • η, ⟨hsmul r hrpos.le η hηK, by simp [hη2]⟩, rfl⟩
    have := hfC _ hmem
    rw [hf, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    have e : ψ₁ * (r * ℓ₁ η) + ψ₃ * (r * ℓ₃ η) = r * v := by rw [hv]; ring
    rw [e, hr, div_mul_cancel₀ _ hneg.ne] at this
    linarith
  refine ⟨ψ₁, -(ψ₁ * ℓ₁ η₀ + ψ₃ * ℓ₃ η₀), ψ₃, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    set ε : ℝ := ψ₁ / (2 * (|ψ₃| + 1)) with hε
    have hεpos : 0 < ε := by positivity
    have h1 := hQneg 1 (-ε) one_pos (by linarith)
    have h2 : ψ₃ * ε ≤ |ψ₃| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hεpos.le
    have h3 : |ψ₃| * ε ≤ ψ₁ / 2 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg ψ₃]
    linarith
  · by_contra h
    push Not at h
    set ε : ℝ := -ψ₃ / (2 * (|ψ₁| + 1)) with hε
    have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
    have h1 := hQneg ε (-1) hεpos (by norm_num)
    have h2 : ψ₁ * ε ≥ -(|ψ₁| * ε) := by
      nlinarith [neg_abs_le ψ₁]
    have h3 : |ψ₁| * ε ≤ -ψ₃ / 2 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg ψ₁]
    linarith
  · by_contra h
    push Not at h
    have := hQneg 1 (-1) one_pos (by norm_num)
    rw [h.1, h.2] at this
    linarith
  · intro η hηK
    set η' : T := η - ℓ₂ η • η₀ with hη'
    have hη'K : η' ∈ K := by
      rcases le_or_gt 0 (ℓ₂ η) with hc | hc
      · have := hadd η hηK _ (hsmul (ℓ₂ η) hc _ h₀')
        rwa [smul_neg, ← sub_eq_add_neg] at this
      · have := hadd η hηK _ (hsmul (-ℓ₂ η) (by linarith) _ h₀)
        rwa [neg_smul, ← sub_eq_add_neg] at this
    have hη'2 : ℓ₂ η' = 0 := by simp [hη', hℓ₂]
    have := hCpos η' hη'K hη'2
    simp only [hη', map_sub, map_smul, smul_eq_mul] at this
    nlinarith

end HolmstromProofs.H79R1
