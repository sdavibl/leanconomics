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
import Papers.Holmstrom1979.ReferenceMeasure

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

namespace Papers.Holmstrom1979

open MeasureTheory

section ConeCarrier

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α}

/-- A test function cut to a measurable set is still a test function. -/
lemma aux_cone_indicator_mem {hE : Monotone E} {η : α → ℝ} (hη : η ∈ auxGenTest μ E hE)
    {Z : Set α} (hZ : MeasurableSet Z) : Z.indicator η ∈ auxGenTest μ E hE := by
  obtain ⟨hm, ⟨C, hC⟩, ⟨n, hn⟩⟩ := hη
  refine ⟨hm.indicator hZ, ⟨C, ?_⟩, ⟨n, ?_⟩⟩
  · filter_upwards [hC] with p hp
    by_cases hpZ : p ∈ Z
    · rw [Set.indicator_of_mem hpZ]; exact hp
    · rw [Set.indicator_of_notMem hpZ, norm_zero]; exact (norm_nonneg _).trans hp
  · filter_upwards [hn] with p hp hpE
    by_cases hpZ : p ∈ Z
    · rw [Set.indicator_of_mem hpZ]; exact hp hpE
    · rw [Set.indicator_of_notMem hpZ]

/-- **Cone trichotomy (measure version).** Directions are the test functions of the reference with
`η ≤ 0` a.e. on a measurable set `Z`. If some test function `η₀` vanishing on `Z` has
`∫ η₀ w₂ = 1`, then either a direction of the cone has `∫ η w₁ > 0`, `∫ η w₂ = 0`, `∫ η w₃ < 0`,
or there are `ψ₁ ≤ 0 ≤ ψ₃`, not both zero, and `ψ₂` such that `g = ψ₁ w₁ + ψ₂ w₂ + ψ₃ w₃`
vanishes a.e. off `Z` and is `≤ 0` a.e. on `Z`. -/
theorem aux_cone_trichotomy (hE : Monotone E) (hEm : ∀ n, NullMeasurableSet (E n) μ)
    (hcov : ∀ᵐ p ∂μ, ∃ n, p ∈ E n) {Z : Set α} (hZ : MeasurableSet Z) {w₁ w₂ w₃ : α → ℝ}
    (hw₁ : ∀ n, IntegrableOn w₁ (E n) μ) (hw₂ : ∀ n, IntegrableOn w₂ (E n) μ)
    (hw₃ : ∀ n, IntegrableOn w₃ (E n) μ) {η₀ : α → ℝ} (hη₀ : η₀ ∈ auxGenTest μ E hE)
    (hη₀Z : ∀ᵐ p ∂μ, p ∈ Z → η₀ p = 0) (hη₀2 : ∫ p, η₀ p * w₂ p ∂μ = 1) :
    (∃ η ∈ auxGenTest μ E hE, (∀ᵐ p ∂μ, p ∈ Z → η p ≤ 0) ∧ 0 < ∫ p, η p * w₁ p ∂μ ∧
      ∫ p, η p * w₂ p ∂μ = 0 ∧ ∫ p, η p * w₃ p ∂μ < 0) ∨
    (∃ ψ₁ ψ₂ ψ₃ : ℝ, ψ₁ ≤ 0 ∧ 0 ≤ ψ₃ ∧ (ψ₁ ≠ 0 ∨ ψ₃ ≠ 0) ∧
      (∀ᵐ p ∂μ, p ∉ Z → ψ₁ * w₁ p + ψ₂ * w₂ p + ψ₃ * w₃ p = 0) ∧
      (∀ᵐ p ∂μ, p ∈ Z → ψ₁ * w₁ p + ψ₂ * w₂ p + ψ₃ * w₃ p ≤ 0)) := by
  classical
  set T := auxGenTest μ E hE with hTdef
  set K : Set T := {η | ∀ᵐ p ∂μ, p ∈ Z → (η : α → ℝ) p ≤ 0} with hKdef
  have hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
    intro x hx y hy
    have hx' : ∀ᵐ p ∂μ, p ∈ Z → (x : α → ℝ) p ≤ 0 := hx
    have hy' : ∀ᵐ p ∂μ, p ∈ Z → (y : α → ℝ) p ≤ 0 := hy
    show ∀ᵐ p ∂μ, p ∈ Z → ((x + y : T) : α → ℝ) p ≤ 0
    filter_upwards [hx', hy'] with p h1 h2 hpZ
    simp only [Submodule.coe_add, Pi.add_apply]
    linarith [h1 hpZ, h2 hpZ]
  have hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K := by
    intro c hc x hx
    have hx' : ∀ᵐ p ∂μ, p ∈ Z → (x : α → ℝ) p ≤ 0 := hx
    show ∀ᵐ p ∂μ, p ∈ Z → ((c • x : T) : α → ℝ) p ≤ 0
    filter_upwards [hx'] with p h1 hpZ
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc (h1 hpZ)
  set e₀ : T := ⟨η₀, hη₀⟩ with he₀
  have he₀K : e₀ ∈ K := by
    filter_upwards [hη₀Z] with p hp hpZ
    show η₀ p ≤ 0
    rw [hp hpZ]
  have he₀K' : -e₀ ∈ K := by
    filter_upwards [hη₀Z] with p hp hpZ
    show -η₀ p ≤ 0
    rw [hp hpZ, neg_zero]
  set ℓ₁ := auxGenEll hE w₁ hw₁ with hℓ₁
  set ℓ₂ := auxGenEll hE w₂ hw₂ with hℓ₂
  set ℓ₃ := auxGenEll hE w₃ hw₃ with hℓ₃
  have hℓ₂e : ℓ₂ e₀ = 1 := hη₀2
  rcases HolmstromProofs.H79R1.cone_alternative K hadd hsmul ℓ₁ ℓ₂ ℓ₃ e₀ he₀K he₀K' hℓ₂e with
    ⟨η, hηK, h1, h2, h3⟩ | ⟨ψ₁, ψ₂, ψ₃, hψ₁, hψ₃, hψ, hpos⟩
  · exact Or.inl ⟨η, η.2, hηK, h1, h2, h3⟩
  right
  set g : α → ℝ := fun p => ψ₁ * w₁ p + ψ₂ * w₂ p + ψ₃ * w₃ p with hg
  have hgi : ∀ n, IntegrableOn g (E n) μ := fun n =>
    (((hw₁ n).const_mul ψ₁).add ((hw₂ n).const_mul ψ₂)).add ((hw₃ n).const_mul ψ₃)
  have hint : ∀ {w : α → ℝ}, (∀ n, IntegrableOn w (E n) μ) → ∀ η ∈ T,
      Integrable (fun p => η p * w p) μ := fun hw η hη => aux_gen_integrable_mul_of_mem hw hη
  have hlin : ∀ η : T, ψ₁ * ℓ₁ η + ψ₂ * ℓ₂ η + ψ₃ * ℓ₃ η = ∫ p, (η : α → ℝ) p * g p ∂μ := by
    intro η
    have i1 := (hint hw₁ η η.2).const_mul ψ₁
    have i2 := (hint hw₂ η η.2).const_mul ψ₂
    have i3 := (hint hw₃ η η.2).const_mul ψ₃
    have e : (fun p => (η : α → ℝ) p * g p) = fun p =>
        ψ₁ * ((η : α → ℝ) p * w₁ p) + ψ₂ * ((η : α → ℝ) p * w₂ p) +
          ψ₃ * ((η : α → ℝ) p * w₃ p) := by
      funext p; rw [hg]; ring
    have i12 : Integrable (fun p => ψ₁ * ((η : α → ℝ) p * w₁ p) +
        ψ₂ * ((η : α → ℝ) p * w₂ p)) μ := i1.add i2
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul]
    rfl
  have hposg : ∀ η ∈ T, (∀ᵐ p ∂μ, p ∈ Z → η p ≤ 0) → 0 ≤ ∫ p, η p * g p ∂μ := by
    intro η hη hηZ
    have := hpos ⟨η, hη⟩ hηZ
    rwa [hlin] at this
  refine ⟨ψ₁, ψ₂, ψ₃, hψ₁, hψ₃, hψ, ?_, ?_⟩
  · -- off `Z`: `g = 0`
    have h0 : (Zᶜ.indicator g) =ᵐ[μ] 0 := by
      refine aux_gen_ae_eq_zero_of_ell (hE := hE) hEm hcov (fun n => (hgi n).indicator hZ.compl)
        (fun η hη => ?_)
      have hζ := aux_cone_indicator_mem hη hZ.compl
      have hζZ : ∀ᵐ p ∂μ, p ∈ Z → Zᶜ.indicator η p ≤ 0 := Filter.Eventually.of_forall
        fun p hpZ => by rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hpZ)]
      have hζZ' : ∀ᵐ p ∂μ, p ∈ Z → (-Zᶜ.indicator η) p ≤ 0 := Filter.Eventually.of_forall
        fun p hpZ => by
          rw [Pi.neg_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hpZ), neg_zero]
      have a1 := hposg _ hζ hζZ
      have a2 := hposg _ (T.neg_mem hζ) hζZ'
      have e : (fun p => η p * Zᶜ.indicator g p) = fun p => Zᶜ.indicator η p * g p := by
        funext p
        by_cases hp : p ∈ Zᶜ
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero, zero_mul]
      have e2 : (fun p => (-Zᶜ.indicator η) p * g p) = fun p => -(Zᶜ.indicator η p * g p) := by
        funext p; rw [Pi.neg_apply, neg_mul]
      rw [e2, integral_neg] at a2
      rw [e]
      linarith
    filter_upwards [h0] with p hp hpZ
    rw [Set.indicator_of_mem hpZ] at hp
    exact hp
  · -- on `Z`: `g ≤ 0`
    have hn : ∀ n, 0 ≤ᵐ[μ.restrict (E n)] fun p => -Z.indicator g p := by
      intro n
      refine ae_nonneg_of_forall_setIntegral_nonneg ((hgi n).indicator hZ).neg
        (fun B hB _ => ?_)
      have hζ := aux_gen_indicator_mem (hE := hE) n (hEm n) hB
      have hζZ := aux_cone_indicator_mem hζ hZ
      have hneg : ∀ᵐ p ∂μ, p ∈ Z →
          (-Z.indicator ((B ∩ E n).indicator fun _ => (1 : ℝ))) p ≤ 0 :=
        Filter.Eventually.of_forall fun p _ => by
          rw [Pi.neg_apply, neg_nonpos]
          exact Set.indicator_nonneg (fun q _ => Set.indicator_nonneg
            (fun _ _ => zero_le_one) q) p
      have a := hposg _ (T.neg_mem hζZ) hneg
      have e : (fun p => (-Z.indicator ((B ∩ E n).indicator fun _ => (1 : ℝ))) p * g p) =
          (B ∩ E n).indicator (fun p => -Z.indicator g p) := by
        funext p
        by_cases hp : p ∈ B ∩ E n
        · rw [Set.indicator_of_mem hp, Pi.neg_apply]
          by_cases hpZ : p ∈ Z
          · rw [Set.indicator_of_mem hpZ, Set.indicator_of_mem hpZ, Set.indicator_of_mem hp]
            ring
          · rw [Set.indicator_of_notMem hpZ, Set.indicator_of_notMem hpZ]; ring
        · rw [Set.indicator_of_notMem hp, Pi.neg_apply]
          by_cases hpZ : p ∈ Z
          · rw [Set.indicator_of_mem hpZ, Set.indicator_of_notMem hp]; ring
          · rw [Set.indicator_of_notMem hpZ]; ring
      rw [e, integral_indicator₀ (hB.nullMeasurableSet.inter (hEm n)),
        ← Measure.restrict_restrict hB] at a
      exact a
    have hn' : ∀ n, ∀ᵐ p ∂μ, p ∈ E n → 0 ≤ -Z.indicator g p := fun n =>
      (ae_restrict_iff'₀ (hEm n)).mp (hn n)
    rw [← ae_all_iff] at hn'
    filter_upwards [hn', hcov] with p hp hpc hpZ
    obtain ⟨n, hpn⟩ := hpc
    have := hp n hpn
    rw [Set.indicator_of_mem hpZ] at this
    linarith

end ConeCarrier

end Papers.Holmstrom1979
