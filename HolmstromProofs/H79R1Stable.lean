/-
`H79-R1` — a stable temptation profile: the signed tangent and a four-functional alternative.

Mathematical notes: `notas/H79R1-gap-farActions.md`, sections 20, 21 and 23.

`lcz_delta_le` (`H79R1ConeFar.lean`) bounds the change of a high action's utility under the
reference's perturbation by `|σ_t − s|·coneWeight`, which throws away the cancellation between
states where the pay goes up and states where it goes down. Keeping the sign:

* `lcs_expand` — on the good set, `(σ_t − s)·U'(s) − t·η` lies in `[0, ε·|t|·|η|]` for small `t`
  (concavity of `U = H(·, a)` and uniform continuity of `U'` on a compact wage window);
* hence, by the tangent of `H(·, b)` at `s`, the change of the agent's utility at a high action `b`
  is at most `t·∫ (η + ε|η|)·∂H/∂w(s, b)·f_b / U'(s)` up to the absolute value of the remainder.

`TemptationProfileStable q` (a **new case hypothesis, flagged**) asks that, over each pay band, the
marginal temptation `∂H/∂w(s, b)·f_b` of the high actions be `T(b)·q + r_b` with `T(b) ≥ 0` and
`∫ |r_b|` at most a constant times the utility slack `EU_s(a) − EU_s(b)` (since 18/12; the first
version asked `∫ |r_b|` bounded, `TemptationProfileStableBounded`, which implies the present one,
`temptationProfileStable_of_bounded`). Then every test direction with `∫ η·q/U'(s) < 0` keeps the
far actions out
(`lcs_far_excluded`), and the trichotomy becomes a **four-functional alternative**
(`four_alternative`, Gordan in `ℝ³`): either a direction raises the agent's utility at `a`, keeps the
first-order condition, lowers the principal's cost and has `∫ η·q/U'(s) < 0` (domination,
`lcs_dominates_caseA`), or multipliers `ψ₁ ≤ 0 ≤ ψ₃`, `ψ₄ ≥ 0`, not all zero, and `ψ₂` make
`ψ₁ f_a + ψ₂ (f_a' + κ f_a) + ψ₃ mrs·f_a + ψ₄ q/U'(s)` vanish almost everywhere
(`StableCertificate`).

Declarations with the `lcs` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
-/
import HolmstromProofs.H79R1ConeRZero
import HolmstromProofs.H79R1Slack

open MeasureTheory Set Filter Topology

namespace HolmstromProofs.H79R1

/-- **Four-functional alternative (Gordan, finite-dimensional image).** For linear functionals
`ℓ₁, ℓ₂, ℓ₃, ℓ₄` on a real vector space, either some `η` has `ℓ₁ η > 0`, `ℓ₂ η = 0`, `ℓ₃ η < 0`,
`ℓ₄ η < 0`, or there are `ψ₁ ≤ 0`, `ψ₃ ≥ 0`, `ψ₄ ≥ 0`, not all zero, and `ψ₂` with
`ψ₁ ℓ₁ + ψ₂ ℓ₂ + ψ₃ ℓ₃ + ψ₄ ℓ₄ = 0`. Unlike `cone_alternative`, no direction with `ℓ₂ η₀ = 1` is
needed: the certificate is an identity. -/
theorem four_alternative {T : Type*} [AddCommGroup T] [Module ℝ T] (ℓ₁ ℓ₂ ℓ₃ ℓ₄ : T →ₗ[ℝ] ℝ) :
    (∃ η, 0 < ℓ₁ η ∧ ℓ₂ η = 0 ∧ ℓ₃ η < 0 ∧ ℓ₄ η < 0) ∨
    (∃ ψ₁ ψ₂ ψ₃ ψ₄ : ℝ, ψ₁ ≤ 0 ∧ 0 ≤ ψ₃ ∧ 0 ≤ ψ₄ ∧ (ψ₁ ≠ 0 ∨ ψ₃ ≠ 0 ∨ ψ₄ ≠ 0) ∧
      ∀ η, ψ₁ * ℓ₁ η + ψ₂ * ℓ₂ η + ψ₃ * ℓ₃ η + ψ₄ * ℓ₄ η = 0) := by
  by_cases hA : ∃ η, 0 < ℓ₁ η ∧ ℓ₂ η = 0 ∧ ℓ₃ η < 0 ∧ ℓ₄ η < 0
  · exact Or.inl hA
  right
  push Not at hA
  set C : Set (ℝ × ℝ × ℝ) := (fun η => (ℓ₁ η, ℓ₃ η, ℓ₄ η)) '' {η | ℓ₂ η = 0} with hCdef
  set Q : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1 ∧ q.2.1 < 0 ∧ q.2.2 < 0} with hQdef
  have hCconv : Convex ℝ C := by
    rintro _ ⟨x, hx2, rfl⟩ _ ⟨y, hy2, rfl⟩ a b _ _ _
    refine ⟨a • x + b • y, ?_, ?_⟩
    · simp only [mem_setOf_eq] at hx2 hy2 ⊢
      simp [hx2, hy2]
    · simp
  have hQconv : Convex ℝ Q := by
    rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
    show 0 < (a • x + b • y).1 ∧ (a • x + b • y).2.1 < 0 ∧ (a • x + b • y).2.2 < 0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab
      exact ⟨by linarith, by linarith, by linarith⟩
    · refine ⟨?_, ?_, ?_⟩
      · nlinarith [mul_pos ha' hx1, mul_nonneg hb hy1.le]
      · nlinarith [mul_neg_of_pos_of_neg ha' hx2, mul_nonpos_of_nonneg_of_nonpos hb hy2.le]
      · nlinarith [mul_neg_of_pos_of_neg ha' hx3, mul_nonpos_of_nonneg_of_nonpos hb hy3.le]
  have hQopen : IsOpen Q :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const))
  have hdisj : Disjoint Q C := by
    rw [Set.disjoint_left]
    rintro q ⟨hq1, hq2, hq3⟩ ⟨η, hη2, rfl⟩
    exact absurd hq3 (not_lt.2 (hA η hq1 hη2 hq2))
  obtain ⟨f, u, hfQ, hfC⟩ := geometric_hahn_banach_open hQconv hQopen hCconv hdisj
  have h0C : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ C := ⟨0, by simp, by simp⟩
  have hu : u ≤ 0 := by
    have := hfC _ h0C
    rwa [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ × ℝ) from rfl, map_zero] at this
  set ψ₁ : ℝ := f (1, 0, 0) with hψ₁
  set ψ₃ : ℝ := f (0, 1, 0) with hψ₃
  set ψ₄ : ℝ := f (0, 0, 1) with hψ₄
  have hf : ∀ x y z : ℝ, f (x, y, z) = ψ₁ * x + ψ₃ * y + ψ₄ * z := by
    intro x y z
    have e : ((x, y, z) : ℝ × ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        y • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + z • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hQneg : ∀ x y z : ℝ, 0 < x → y < 0 → z < 0 → ψ₁ * x + ψ₃ * y + ψ₄ * z < 0 := by
    intro x y z hx hy hz
    have := hfQ (x, y, z) ⟨hx, hy, hz⟩
    rw [hf] at this
    linarith
  -- `f` vanishes on the image of `ker ℓ₂`
  have hCzero : ∀ η, ℓ₂ η = 0 → ψ₁ * ℓ₁ η + ψ₃ * ℓ₃ η + ψ₄ * ℓ₄ η = 0 := by
    intro η hη2
    set v := ψ₁ * ℓ₁ η + ψ₃ * ℓ₃ η + ψ₄ * ℓ₄ η with hv
    have hmem : ∀ r : ℝ, (ℓ₁ (r • η), ℓ₃ (r • η), ℓ₄ (r • η)) ∈ C := fun r =>
      ⟨r • η, by simp [hη2], rfl⟩
    have hle : ∀ r : ℝ, u ≤ r * v := by
      intro r
      have := hfC _ (hmem r)
      rw [hf, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at this
      have e : ψ₁ * (r * ℓ₁ η) + ψ₃ * (r * ℓ₃ η) + ψ₄ * (r * ℓ₄ η) = r * v := by rw [hv]; ring
      linarith
    by_contra hne
    have h := hle ((u - 1) / v)
    rw [div_mul_cancel₀ _ hne] at h
    linarith
  -- the identity, with `ψ₂` read off `ℓ₂`
  have hid : ∃ ψ₂ : ℝ, ∀ η, ψ₁ * ℓ₁ η + ψ₂ * ℓ₂ η + ψ₃ * ℓ₃ η + ψ₄ * ℓ₄ η = 0 := by
    by_cases hℓ₂ : ∃ η₀, ℓ₂ η₀ ≠ 0
    · obtain ⟨η₀, hη₀⟩ := hℓ₂
      refine ⟨-(ψ₁ * ℓ₁ η₀ + ψ₃ * ℓ₃ η₀ + ψ₄ * ℓ₄ η₀) / ℓ₂ η₀, fun η => ?_⟩
      set r : ℝ := ℓ₂ η / ℓ₂ η₀ with hr
      have h := hCzero (η - r • η₀) (by
        rw [map_sub, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ hη₀, sub_self])
      simp only [map_sub, map_smul, smul_eq_mul] at h
      rw [hr] at h
      field_simp
      field_simp at h
      linear_combination h
    · push Not at hℓ₂
      exact ⟨0, fun η => by have := hCzero η (hℓ₂ η); linarith⟩
  obtain ⟨ψ₂, hψ₂⟩ := hid
  refine ⟨ψ₁, ψ₂, ψ₃, ψ₄, ?_, ?_, ?_, ?_, hψ₂⟩
  · -- `ψ₁ ≤ 0`
    by_contra h
    push Not at h
    set ε : ℝ := ψ₁ / (2 * (|ψ₃| + |ψ₄| + 1)) with hε
    have hεpos : 0 < ε := by positivity
    have h1 := hQneg 1 (-ε) (-ε) one_pos (by linarith) (by linarith)
    have h2 : ψ₃ * ε ≤ |ψ₃| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hεpos.le
    have h3 : ψ₄ * ε ≤ |ψ₄| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hεpos.le
    have h4 : (|ψ₃| + |ψ₄|) * ε ≤ ψ₁ / 2 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg ψ₃, abs_nonneg ψ₄]
    nlinarith
  · -- `ψ₃ ≥ 0`
    by_contra h
    push Not at h
    set ε : ℝ := -ψ₃ / (2 * (|ψ₁| + |ψ₄| + 1)) with hε
    have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
    have h1 := hQneg ε (-1) (-ε) hεpos (by norm_num) (by linarith)
    have h2 : -(|ψ₁| * ε) ≤ ψ₁ * ε := by nlinarith [neg_abs_le ψ₁]
    have h3 : ψ₄ * ε ≤ |ψ₄| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hεpos.le
    have h4 : (|ψ₁| + |ψ₄|) * ε ≤ -ψ₃ / 2 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg ψ₁, abs_nonneg ψ₄]
    nlinarith
  · -- `ψ₄ ≥ 0`
    by_contra h
    push Not at h
    set ε : ℝ := -ψ₄ / (2 * (|ψ₁| + |ψ₃| + 1)) with hε
    have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
    have h1 := hQneg ε (-ε) (-1) hεpos (by linarith) (by norm_num)
    have h2 : -(|ψ₁| * ε) ≤ ψ₁ * ε := by nlinarith [neg_abs_le ψ₁]
    have h3 : ψ₃ * ε ≤ |ψ₃| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hεpos.le
    have h4 : (|ψ₁| + |ψ₃|) * ε ≤ -ψ₄ / 2 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg ψ₁, abs_nonneg ψ₃]
    nlinarith
  · -- not all zero
    by_contra h
    push Not at h
    have := hQneg 1 (-1) (-1) one_pos (by norm_num) (by norm_num)
    rw [h.1, h.2.1, h.2.2] at this
    linarith

end HolmstromProofs.H79R1

namespace Papers.Holmstrom1979

section FourCarrier

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α}

/-- **Four-functional alternative (measure version).** With the reference's test functions and
four weights integrable on each `E n`: either a test function has `∫ η w₁ > 0`, `∫ η w₂ = 0`,
`∫ η w₃ < 0`, `∫ η w₄ < 0`, or there are `ψ₁ ≤ 0`, `ψ₃ ≥ 0`, `ψ₄ ≥ 0`, not all zero, and `ψ₂`
with `ψ₁ w₁ + ψ₂ w₂ + ψ₃ w₃ + ψ₄ w₄ = 0` almost everywhere. -/
theorem aux_four_alternative (hE : Monotone E) (hEm : ∀ n, NullMeasurableSet (E n) μ)
    (hcov : ∀ᵐ p ∂μ, ∃ n, p ∈ E n) {w₁ w₂ w₃ w₄ : α → ℝ}
    (hw₁ : ∀ n, IntegrableOn w₁ (E n) μ) (hw₂ : ∀ n, IntegrableOn w₂ (E n) μ)
    (hw₃ : ∀ n, IntegrableOn w₃ (E n) μ) (hw₄ : ∀ n, IntegrableOn w₄ (E n) μ) :
    (∃ η ∈ auxGenTest μ E hE, 0 < ∫ p, η p * w₁ p ∂μ ∧ ∫ p, η p * w₂ p ∂μ = 0 ∧
      ∫ p, η p * w₃ p ∂μ < 0 ∧ ∫ p, η p * w₄ p ∂μ < 0) ∨
    (∃ ψ₁ ψ₂ ψ₃ ψ₄ : ℝ, ψ₁ ≤ 0 ∧ 0 ≤ ψ₃ ∧ 0 ≤ ψ₄ ∧ (ψ₁ ≠ 0 ∨ ψ₃ ≠ 0 ∨ ψ₄ ≠ 0) ∧
      ∀ᵐ p ∂μ, ψ₁ * w₁ p + ψ₂ * w₂ p + ψ₃ * w₃ p + ψ₄ * w₄ p = 0) := by
  set ℓ₁ := auxGenEll hE w₁ hw₁ with hℓ₁
  set ℓ₂ := auxGenEll hE w₂ hw₂ with hℓ₂
  set ℓ₃ := auxGenEll hE w₃ hw₃ with hℓ₃
  set ℓ₄ := auxGenEll hE w₄ hw₄ with hℓ₄
  rcases HolmstromProofs.H79R1.four_alternative ℓ₁ ℓ₂ ℓ₃ ℓ₄ with
    ⟨η, h1, h2, h3, h4⟩ | ⟨ψ₁, ψ₂, ψ₃, ψ₄, hψ₁, hψ₃, hψ₄, hψ, hid⟩
  · exact Or.inl ⟨η, η.2, h1, h2, h3, h4⟩
  right
  refine ⟨ψ₁, ψ₂, ψ₃, ψ₄, hψ₁, hψ₃, hψ₄, hψ, ?_⟩
  set g : α → ℝ := fun p => ψ₁ * w₁ p + ψ₂ * w₂ p + ψ₃ * w₃ p + ψ₄ * w₄ p with hg
  have hgi : ∀ n, IntegrableOn g (E n) μ := fun n =>
    ((((hw₁ n).const_mul ψ₁).add ((hw₂ n).const_mul ψ₂)).add ((hw₃ n).const_mul ψ₃)).add
      ((hw₄ n).const_mul ψ₄)
  have h0 : ∀ η ∈ auxGenTest μ E hE, ∫ p, η p * g p ∂μ = 0 := by
    intro η hη
    have i1 := (aux_gen_integrable_mul_of_mem hw₁ hη).const_mul ψ₁
    have i2 := (aux_gen_integrable_mul_of_mem hw₂ hη).const_mul ψ₂
    have i3 := (aux_gen_integrable_mul_of_mem hw₃ hη).const_mul ψ₃
    have i4 := (aux_gen_integrable_mul_of_mem hw₄ hη).const_mul ψ₄
    have e : (fun p => η p * g p) = fun p =>
        ψ₁ * (η p * w₁ p) + ψ₂ * (η p * w₂ p) + ψ₃ * (η p * w₃ p) + ψ₄ * (η p * w₄ p) := by
      funext p; rw [hg]; ring
    have i12 : Integrable (fun p => ψ₁ * (η p * w₁ p) + ψ₂ * (η p * w₂ p)) μ := i1.add i2
    have i123 : Integrable (fun p => ψ₁ * (η p * w₁ p) + ψ₂ * (η p * w₂ p) +
        ψ₃ * (η p * w₃ p)) μ := i12.add i3
    rw [e, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
    exact hid ⟨η, hη⟩
  have := aux_gen_ae_eq_zero_of_ell (hE := hE) hEm hcov hgi h0
  filter_upwards [this] with p hp
  exact hp

end FourCarrier

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- **Stable temptation profile** (flagged: a new case hypothesis, not in the paper). A measurable
`q ≥ 0`, integrable over each pay band `{s(x) ∈ [c + γ, m]}`, such that along the high actions the
marginal temptation `∂H/∂w (s(x), b)·f(x, y, b)` is, over each band, a nonnegative multiple
`T·q` of the **fixed** profile `q` up to a remainder whose integrated absolute value is at most
`C₀` times the utility slack `EU_s(a) − EU_s(b)` of the action, uniformly in the high actions
`b ≥ a + ρ`. Since 18/12; the first version (`TemptationProfileStableBounded`, bounded remainder)
implies this one (`temptationProfileStable_of_bounded`). With `q = 0` this is
`TemptationSlackBounded` without the absolute value inside; the interesting case is `T(b)`
growing faster than the slack: the temptation explodes, but always with the same shape. -/
def TemptationProfileStable (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (q : ℝ × Y → ℝ) :
    Prop :=
  AEStronglyMeasurable q M.ν ∧ (∀ᵐ p ∂M.ν, 0 ≤ q p) ∧
  ∀ γ m ρ : ℝ, 0 < γ → 0 < ρ →
    Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator q) M.ν ∧
    ∃ C₀, ∀ b ∈ M.A, a + ρ ≤ b → ∃ T : ℝ, 0 ≤ T ∧
      Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p)) M.ν ∧
      ∫ p, |{p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) p| ∂M.ν ≤
        C₀ * (M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b)

/-- The first version of `TemptationProfileStable` (17/12): the remainder is bounded uniformly in
the high actions. -/
def TemptationProfileStableBounded (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ)
    (q : ℝ × Y → ℝ) : Prop :=
  AEStronglyMeasurable q M.ν ∧ (∀ᵐ p ∂M.ν, 0 ≤ q p) ∧
  ∀ γ m ρ : ℝ, 0 < γ → 0 < ρ →
    Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator q) M.ν ∧
    ∃ C₀, ∀ b ∈ M.A, a + ρ ≤ b → ∃ T : ℝ, 0 ≤ T ∧
      Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p)) M.ν ∧
      ∫ p, |{p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m}.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) p| ∂M.ν ≤ C₀

/-- A bounded remainder is at most a constant times the slack, which is at least `δ(ρ) > 0`
(`AgentChoiceWellSeparated`): the first version of the stable profile implies the present one. -/
lemma temptationProfileStable_of_bounded {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ}
    {q : ℝ × Y → ℝ} (hsep : M.AgentChoiceWellSeparated s a)
    (h : M.TemptationProfileStableBounded s a q) : M.TemptationProfileStable s a q := by
  refine ⟨h.1, h.2.1, fun γ m ρ hγ hρ => ?_⟩
  obtain ⟨hqi, C₀, hC₀⟩ := h.2.2 γ m ρ hγ hρ
  obtain ⟨δ, hδ, hsep'⟩ := hsep ρ hρ
  refine ⟨hqi, max C₀ 0 / δ, fun b hb hab => ?_⟩
  obtain ⟨T, hT, hi, hle⟩ := hC₀ b hb hab
  refine ⟨T, hT, hi, ?_⟩
  have hsl : δ ≤ M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b := by
    have := hsep' b hb (by rw [abs_of_nonneg (by linarith)]; linarith)
    linarith
  have hq : 0 ≤ max C₀ 0 / δ := div_nonneg (le_max_right _ _) hδ.le
  calc _ ≤ max C₀ 0 := hle.trans (le_max_left _ _)
    _ = max C₀ 0 / δ * δ := by field_simp
    _ ≤ max C₀ 0 / δ * (M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b) :=
        mul_le_mul_of_nonneg_left hsl hq

/-- The profile divided by the marginal utility at `a`: `q / U'(s)`, with `U = H(·, a)`. -/
noncomputable def stableWeight (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (q : ℝ × Y → ℝ)
    (p : ℝ × Y) : ℝ :=
  q p / deriv (fun w => M.H w a) (s p.1)

/-- **Stable certificate**: multipliers `ψ₁ ≤ 0 ≤ ψ₃`, `ψ₄ ≥ 0`, not all zero, and `ψ₂` with
`ψ₁ f_a + ψ₂ (f_a' + κ f_a) + ψ₃ mrs·f_a + ψ₄ q/U'(s) = 0` almost everywhere. -/
def StableCertificate (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (q : ℝ × Y → ℝ) : Prop :=
  ∃ ψ₁ ψ₂ ψ₃ ψ₄ : ℝ, ψ₁ ≤ 0 ∧ 0 ≤ ψ₃ ∧ 0 ≤ ψ₄ ∧ (ψ₁ ≠ 0 ∨ ψ₃ ≠ 0 ∨ ψ₄ ≠ 0) ∧
    ∀ᵐ p ∂M.ν, ψ₁ * M.f p.1 p.2 a +
      ψ₂ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
      ψ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) +
      ψ₄ * M.stableWeight s a q p = 0

/-- **Spanned stable profile** (the residual of the stable case): `q/U'(s)` is a.e. a linear
combination `γ₁ f_a + γ₂ (f_a' + κ f_a) + γ₃ mrs·f_a` of the three weights at `a`, with the signs
the certificates produce (since 18/12): `γ₁ ≥ 0 ≥ γ₃` (four-term certificate), or `γ₂ ≥ 0` and
`γ₃ = 0` (global Borch). With these signs no case-A direction and no case-C direction lowers
`∫ η·q/U'(s)`. -/
def StableProfileSpanned (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (q : ℝ × Y → ℝ) :
    Prop :=
  ∃ γ₁ γ₂ γ₃ : ℝ, ((0 ≤ γ₁ ∧ γ₃ ≤ 0) ∨ (0 ≤ γ₂ ∧ γ₃ = 0)) ∧
    ∀ᵐ p ∂M.ν, M.stableWeight s a q p = γ₁ * M.f p.1 p.2 a +
      γ₂ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
      γ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a)

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

/-- **Signed expansion of the perturbation.** For every `ε > 0` there is `t₀ > 0` such that, for
`|t| ≤ t₀` inside the reference's window, on the good set
`0 ≤ (σ_t − s)·U'(s) − t·η ≤ ε·|t|·|η|`, with `U = H(·, a)`. The lower bound is concavity of
`U` (tangent at `s`), the upper bound the tangent at `σ_t` and the uniform continuity of `U'` on
the compact wage window `[c, d + K + 1]`. -/
lemma lcs_expand {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∀ t, |t| ≤ t₀ → |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2 →
      ∀ᵐ p ∂M.ν, p ∈ auxR1Good M s a D n →
        0 ≤ (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 - s p.1) *
          deriv (fun w => M.H w a) (s p.1) - t * η p ∧
        (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 - s p.1) *
          deriv (fun w => M.H w a) (s p.1) - t * η p ≤ ε * (|t| * |η p|) := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  have hK1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have hU'c : Continuous (deriv (fun w => M.H w a)) := (H.hconc a H.haA).2.1.continuous
  have huc : UniformContinuousOn (deriv (fun w => M.H w a)) (Icc M.c (M.d + K + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hU'c.continuousOn
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / K) (by positivity)
  refine ⟨δ / (2 * K * (|C| + 1)), by positivity, fun t ht ht1 => ?_⟩
  have hφ := H.hconc a H.haA
  filter_upwards [H.pert_ae hC hn ht1, hC] with p hp hCp hpg
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 with hσ
  have hsI := good_s_mem hpg
  have hU := hp.1
  change M.H σ a = M.H (s p.1) a + t * η p at hU
  -- the two tangents
  have ht1' := HolmstromProofs.H79R1.tangent_le hφ.1 hφ.2.1 hφ.2.2 (s p.1) (σ - s p.1)
  rw [add_sub_cancel] at ht1'
  have ht2' := HolmstromProofs.H79R1.tangent_le hφ.1 hφ.2.1 hφ.2.2 σ (s p.1 - σ)
  rw [add_sub_cancel] at ht2'
  refine ⟨by linarith, ?_⟩
  -- the derivative moves little between `s` and `σ`
  have hd := hp.2.2.2.1
  change |σ - s p.1| ≤ K⁻¹ / 2 at hd
  have hsI' : s p.1 ∈ Icc M.c (M.d + K + 1) := ⟨hsI.1, by linarith [hsI.2]⟩
  have hσI' : σ ∈ Icc M.c (M.d + K + 1) := by
    rw [abs_le] at hd
    exact ⟨hp.2.1.1, by linarith [hsI.2, hd.2]⟩
  have hdist : |σ - s p.1| ≤ K * (|t| * |η p|) := hp.2.2.1
  have hηC : |η p| ≤ |C| := hCp.trans (le_abs_self C)
  have hδ' : K * (|t| * |η p|) < δ := by
    have h1 : K * (|t| * |η p|) ≤ K * (δ / (2 * K * (|C| + 1)) * |C|) := by
      gcongr
    have h2 : K * (δ / (2 * K * (|C| + 1)) * |C|) < δ := by
      rw [show K * (δ / (2 * K * (|C| + 1)) * |C|) = δ * (|C| / (2 * (|C| + 1))) by
        field_simp]
      have : |C| / (2 * (|C| + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
      nlinarith
    linarith
  have hU'd : |deriv (fun w => M.H w a) (s p.1) - deriv (fun w => M.H w a) σ| < ε / K := by
    have := hδU (s p.1) hsI' σ hσI' (by
      rw [Real.dist_eq, abs_sub_comm]; exact hdist.trans_lt hδ')
    rwa [Real.dist_eq] at this
  have hprod : (σ - s p.1) * (deriv (fun w => M.H w a) (s p.1) - deriv (fun w => M.H w a) σ) ≤
      ε * (|t| * |η p|) := by
    calc (σ - s p.1) * (deriv (fun w => M.H w a) (s p.1) - deriv (fun w => M.H w a) σ)
        ≤ |σ - s p.1| * |deriv (fun w => M.H w a) (s p.1) - deriv (fun w => M.H w a) σ| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ (K * (|t| * |η p|)) * (ε / K) :=
          mul_le_mul hdist hU'd.le (abs_nonneg _) (by positivity)
      _ = ε * (|t| * |η p|) := by field_simp
  nlinarith

omit H in
/-- The pointwise inequality behind `lcs_delta_le`, on real numbers: with `u = U'(s) ≥ 1/K`,
`(σ − s)·u − t·η ∈ [0, ε·|t|·|η|]`, `v = D·f = T·q + r`, `T, q ≥ 0`, `0 ≤ t`, `0 ≤ ε ≤ 1` and
`|η| ≤ C`, the tangent term `(σ − s)·D·f` is at most
`t·T·(η + ε|η|)·q/u + 2·t·C·K·|r|`. -/
lemma lcs_real_bound {σ s u D f η q T t ε C K : ℝ} (hK : 0 < K) (hu : K⁻¹ ≤ u) (hq : 0 ≤ q)
    (hT : 0 ≤ T) (ht : 0 ≤ t) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hηC : |η| ≤ C)
    (he0 : 0 ≤ (σ - s) * u - t * η) (he1 : (σ - s) * u - t * η ≤ ε * (|t| * |η|)) :
    (σ - s) * D * f ≤ t * T * (η * (q / u)) + t * T * ε * (|η| * (q / u)) +
      t * (2 * C * K) * |D * f - T * q| := by
  have hupos : 0 < u := lt_of_lt_of_le (inv_pos.2 hK) hu
  have hu0 : u ≠ 0 := hupos.ne'
  have hKu : 1 ≤ K * u := by
    have := mul_le_mul_of_nonneg_left hu hK.le
    rwa [mul_inv_cancel₀ hK.ne'] at this
  have hta : |t| = t := abs_of_nonneg ht
  have hC0 : 0 ≤ C := (abs_nonneg η).trans hηC
  set e := (σ - s) * u - t * η with he
  set v := D * f with hv
  set r := v - T * q with hr
  have hvr : v = T * q + r := by rw [hr]; ring
  have h1 : t * η * v ≤ t * T * η * q + t * (|η| * |r|) := by
    have hηr : η * r ≤ |η| * |r| := by rw [← abs_mul]; exact le_abs_self _
    calc t * η * v = t * T * η * q + t * (η * r) := by rw [hvr]; ring
      _ ≤ t * T * η * q + t * (|η| * |r|) := by
          have := mul_le_mul_of_nonneg_left hηr ht
          linarith
  have h2 : e * v ≤ ε * (t * |η|) * (T * q + |r|) := by
    have hvabs : |v| ≤ T * q + |r| := by
      rw [hvr]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hT hq)]
    have he1' : e ≤ ε * (t * |η|) := by rw [← hta]; exact he1
    calc e * v ≤ e * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) he0
      _ ≤ ε * (t * |η|) * |v| := mul_le_mul_of_nonneg_right he1' (abs_nonneg v)
      _ ≤ ε * (t * |η|) * (T * q + |r|) :=
          mul_le_mul_of_nonneg_left hvabs (by positivity)
  have h3 : t * (1 + ε) * |η| * |r| ≤ t * (2 * C * K) * u * |r| := by
    have h31 : (1 + ε) * |η| ≤ 2 * C * (K * u) := by
      have a1 : (1 + ε) * |η| ≤ 2 * |η| := by nlinarith [abs_nonneg η]
      have a2 : 2 * |η| ≤ 2 * C := by linarith
      have a3 : 2 * C ≤ 2 * C * (K * u) := by nlinarith
      linarith
    have h32 := mul_le_mul_of_nonneg_left h31 (mul_nonneg ht (abs_nonneg r))
    calc t * (1 + ε) * |η| * |r| = t * |r| * ((1 + ε) * |η|) := by ring
      _ ≤ t * |r| * (2 * C * (K * u)) := h32
      _ = t * (2 * C * K) * u * |r| := by ring
  have key : (σ - s) * D * f * u ≤
      t * T * η * q + t * T * ε * |η| * q + t * (2 * C * K) * u * |r| := by
    have e1 : (σ - s) * D * f * u = t * η * v + e * v := by rw [he, hv]; ring
    rw [e1]
    have e2 : ε * (t * |η|) * (T * q + |r|) = t * T * ε * |η| * q + t * ε * |η| * |r| := by ring
    have e3 : t * (1 + ε) * |η| * |r| = t * (|η| * |r|) + t * ε * |η| * |r| := by ring
    linarith
  have hgoal : (σ - s) * D * f * u ≤ (t * T * (η * (q / u)) + t * T * ε * (|η| * (q / u)) +
      t * (2 * C * K) * |D * f - T * q|) * u := by
    have e4 : (t * T * (η * (q / u)) + t * T * ε * (|η| * (q / u)) +
        t * (2 * C * K) * |D * f - T * q|) * u =
        t * T * η * q + t * T * ε * |η| * q + t * (2 * C * K) * u * |r| := by
      rw [hr, hv]; field_simp
    rw [e4]; exact key
  exact le_of_mul_le_mul_right hgoal hupos

/-- A bounded direction living on a good set, times the stable weight `q/U'(s)`, is integrable. -/
lemma lcs_weight_integrable {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) :
    Integrable (fun p => η p * M.stableWeight s a q p) M.ν := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)} with hB
  obtain ⟨hqB, -⟩ := hst.2.2 K⁻¹ (M.d + K) 1 (by positivity) one_pos
  set m : ℝ × Y → ℝ := fun p => η p / deriv (fun w => M.H w a) (s p.1) with hm
  have hmm : AEStronglyMeasurable m M.ν :=
    (hηm.aemeasurable.div (H.aemeas_Hw H.haA H.hsm)).aestronglyMeasurable
  have hmb : ∀ᵐ p ∂M.ν, ‖m p‖ ≤ |C| * K := by
    filter_upwards [hC, hn] with p hCp hnp
    by_cases hpg : p ∈ auxR1Good M s a D n
    · have hu := H.good_Hw_pos hpg
      have hupos : 0 < deriv (fun w => M.H w a) (s p.1) := lt_of_lt_of_le (by positivity) hu
      rw [Real.norm_eq_abs, hm, abs_div, abs_of_pos hupos, div_le_iff₀ hupos]
      have h1 : |η p| ≤ |C| := hCp.trans (le_abs_self C)
      have h2 : 1 ≤ K * deriv (fun w => M.H w a) (s p.1) := by
        have := mul_le_mul_of_nonneg_left hu hKpos.le
        rwa [mul_inv_cancel₀ hKpos.ne'] at this
      nlinarith [abs_nonneg C, abs_nonneg (η p)]
    · rw [Real.norm_eq_abs, hm]
      simp only [hnp hpg, zero_div, abs_zero]
      positivity
  refine (hqB.bdd_mul hmm hmb).congr ?_
  filter_upwards [hn] with p hnp
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hpB : p ∈ B := ⟨hpg.1.2.1, (good_s_mem hpg).2⟩
    rw [Set.indicator_of_mem hpB]
    simp only [hm, stableWeight]
    ring
  · simp only [hm, stableWeight, hnp hpg, zero_div, zero_mul]

/-- The stable weight is integrable on each good set. -/
lemma lcs_weight_integrableOn {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q) (n : ℕ) :
    IntegrableOn (M.stableWeight s a q) (auxR1Good M s a D n) M.ν := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)} with hB
  obtain ⟨hqB, -⟩ := hst.2.2 K⁻¹ (M.d + K) 1 (by positivity) one_pos
  set m : ℝ × Y → ℝ := fun p => (deriv (fun w => M.H w a) (s p.1))⁻¹ with hm
  have hmm : AEStronglyMeasurable m (M.ν.restrict (auxR1Good M s a D n)) :=
    (H.aemeas_Hw H.haA H.hsm).inv.aestronglyMeasurable.restrict
  have hmb : ∀ᵐ p ∂(M.ν.restrict (auxR1Good M s a D n)), ‖m p‖ ≤ K := by
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hpg
    have hu := H.good_Hw_pos hpg
    have hupos : 0 < deriv (fun w => M.H w a) (s p.1) := lt_of_lt_of_le (by positivity) hu
    rw [Real.norm_eq_abs, hm, abs_inv, abs_of_pos hupos]
    rw [inv_le_comm₀ hupos hKpos]
    exact hu
  refine ((hqB.integrableOn (s := auxR1Good M s a D n)).bdd_mul hmm hmb).congr ?_
  filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hpg
  have hpB : p ∈ B := ⟨hpg.1.2.1, (good_s_mem hpg).2⟩
  rw [Set.indicator_of_mem hpB]
  simp only [hm, stableWeight]
  ring

/-- **Signed bound on a high action's utility** under a stable profile: with the expansion of
`lcs_expand` at the level `ε ≤ 1`, the gain of a high action `b` is at most
`t·(T·(∫ η·q/U' + ε·∫ |η|·q/U') + 2·C·K·∫ |r_b|)`, where `r_b` is the remainder of the profile
over the band `[c + 1/K, d + K]`. -/
lemma lcs_delta_le {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hexp : ∀ᵐ p ∂M.ν, p ∈ auxR1Good M s a D n →
        0 ≤ (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 - s p.1) *
          deriv (fun w => M.H w a) (s p.1) - t * η p ∧
        (SignalModel.auxGenPert (M.auxR1Shadow a) s η t p.1 p.2 - s p.1) *
          deriv (fun w => M.H w a) (s p.1) - t * η p ≤ ε * (|t| * |η p|))
    {b : ℝ} (hb : b ∈ M.A) {q : ℝ × Y → ℝ} (hq0 : ∀ᵐ p ∂M.ν, 0 ≤ q p) {T : ℝ} (hT : 0 ≤ T)
    (hI1 : Integrable (fun p => η p * M.stableWeight s a q p) M.ν)
    (hI2 : Integrable (fun p => |η p| * M.stableWeight s a q p) M.ν)
    (hri : Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹) (M.d + ((n : ℝ) + 1))}.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p)) M.ν) :
    M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
      M.agentEU (payoffOnly s) b ≤
    t * (T * (∫ p, η p * M.stableWeight s a q p ∂M.ν +
        ε * ∫ p, |η p| * M.stableWeight s a q p ∂M.ν) +
      2 * C * ((n : ℝ) + 1) *
        ∫ p, |{p : ℝ × Y | s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹) (M.d + ((n : ℝ) + 1))}.indicator
          (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) p| ∂M.ν) := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)} with hB
  set r : ℝ × Y → ℝ := B.indicator
    (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) with hr
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσ
  have hσc := H.pert_inClass hηm hC hn ht
  rw [H.agentEU_sub hσc hb]
  have hli : Integrable (fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b) M.ν := by
    have := (hσc.2 b hb).sub (H.hsb.1.1.2 b hb)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffOnly]; ring
  set F : ℝ × Y → ℝ := fun p => (t * T) * (η p * M.stableWeight s a q p) +
    (t * T * ε) * (|η p| * M.stableWeight s a q p) + (t * (2 * C * K)) * |r p| with hF
  have hFi : Integrable F M.ν :=
    ((hI1.const_mul _).add (hI2.const_mul _)).add (hri.abs.const_mul _)
  have hFint : ∫ p, F p ∂M.ν = t * (T * (∫ p, η p * M.stableWeight s a q p ∂M.ν +
      ε * ∫ p, |η p| * M.stableWeight s a q p ∂M.ν) + 2 * C * K * ∫ p, |r p| ∂M.ν) := by
    have i1 := hI1.const_mul (t * T)
    have i2 := hI2.const_mul (t * T * ε)
    have i3 := hri.abs.const_mul (t * (2 * C * K))
    have i12 : Integrable (fun p => (t * T) * (η p * M.stableWeight s a q p) +
        (t * T * ε) * (|η p| * M.stableWeight s a q p)) M.ν := i1.add i2
    rw [hF, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    ring
  rw [← hFint]
  refine integral_mono_ae hli hFi ?_
  have hφ := H.hconc b hb
  filter_upwards [H.pert_ae hC hn ht, hC, H.support hb, hexp, hq0, hn] with
    p hp hCp hfp hep hqp hnp
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hu := H.good_Hw_pos hpg
    have hpB : p ∈ B := ⟨hpg.1.2.1, (good_s_mem hpg).2⟩
    obtain ⟨he0, he1⟩ := hep hpg
    have htan := HolmstromProofs.H79R1.tangent_le hφ.1 hφ.2.1 hφ.2.2 (s p.1) (σ p.1 p.2 - s p.1)
    rw [add_sub_cancel] at htan
    have hreal := lcs_real_bound (D := deriv (fun w => M.H w b) (s p.1)) (f := M.f p.1 p.2 b)
      hKpos hu hqp hT ht0 hε0 hε1 hCp he0 he1
    have h1 : (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b ≤
        (σ p.1 p.2 - s p.1) * deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b := by
      have := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 htan) hfp.le
      linarith
    have hrp : r p = deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p := by
      rw [hr, Set.indicator_of_mem hpB]
    simp only [hF, hrp, stableWeight]
    linarith
  · rw [hp.2.2.2.2.1 hpg, sub_self, zero_mul]
    simp only [hF, hnp hpg, zero_mul, abs_zero, mul_zero, zero_add]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hCp
    positivity

/-- **Far actions are excluded under a stable profile**, for `t ≥ 0`, along a direction with
`∫ η·q/U'(s) < 0`: the explosion `T(b)·q` of the temptation is paid by the direction itself, the
expansion error is absorbed by choosing `ε` small relative to `−∫ η·q/U'(s)`, and the remainder,
at most `C₀` times the slack of the action, costs at most half that slack for small `t`. -/
lemma lcs_far_excluded {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h4 : ∫ p, η p * M.stableWeight s a q p ∂M.ν < 0) : lcFarExclPos M s a η := by
  intro ρ hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨-, C₀, hC₀⟩ := hst.2.2 K⁻¹ (M.d + K) ρ (by positivity) hρ
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  have hI1 := H.lcs_weight_integrable hst hηm hC hn
  have hI2 : Integrable (fun p => |η p| * M.stableWeight s a q p) M.ν :=
    H.lcs_weight_integrable hst (continuous_abs.comp_aestronglyMeasurable hηm)
      (by filter_upwards [hC] with p hp; rwa [abs_abs])
      (by filter_upwards [hn] with p hp hpg; rw [hp hpg, abs_zero])
  set L₄ : ℝ := ∫ p, η p * M.stableWeight s a q p ∂M.ν with hL₄
  set A₄ : ℝ := ∫ p, |η p| * M.stableWeight s a q p ∂M.ν with hA₄
  set ε : ℝ := min 1 (-L₄ / (|A₄| + 1)) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεA : L₄ + ε * A₄ ≤ 0 := by
    have h1 : ε * (|A₄| + 1) ≤ -L₄ := by
      have := min_le_right 1 (-L₄ / (|A₄| + 1))
      rw [← hε, le_div_iff₀ (by positivity)] at this
      exact this
    have h2 : ε * A₄ ≤ ε * |A₄| := mul_le_mul_of_nonneg_left (le_abs_self _) hεpos.le
    nlinarith
  obtain ⟨t₀, ht₀, hexp⟩ := H.lcs_expand hC hn hεpos
  set C₀' : ℝ := max C₀ 0 with hC₀'
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  set P : ℝ := 2 * (2 * C * K * C₀') + 1 with hP
  have hPpos : 0 < P := by positivity
  refine ⟨min (min (min (K⁻¹ ^ 2 / 2 / (C + 1)) t₀) (1 / P)) (δ₀ / (4 * Q)), by positivity,
    fun t ht0 ht b hb hab => ?_⟩
  have hta : |t| = t := abs_of_nonneg ht0
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [hta]
    rwa [le_div_iff₀ (by linarith)] at this
  have ht₀' : |t| ≤ t₀ := by
    rw [hta]
    exact ht.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htP : t * P ≤ 1 := by
    have := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hPpos] at this
  have ht2 : Q * |t| ≤ δ₀ / 4 := by
    have := ht.trans (min_le_right _ _)
    rw [hta]
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hW := H.pert_agentEU_a hηm hC hn ht1
  have hℓ := H.phi_abs_le hC H.haA
  have hlow : M.agentEU (payoffOnly s) a - C * |t| ≤
      M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a := by
    rw [hW]
    have : -(C * |t|) ≤ t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν := by
      have h1 := neg_abs_le (t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
      rw [abs_mul] at h1
      have h2 : |t| * |∫ p, η p * M.f p.1 p.2 a ∂M.ν| ≤ |t| * C :=
        mul_le_mul_of_nonneg_left hℓ (abs_nonneg t)
      linarith
    linarith
  have hsb := hsep b hb hab
  have hCt : C * |t| ≤ Q * |t| :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C']) (abs_nonneg t)
  rcases lt_or_ge b a with hba | hba
  · have := H.far_below hηm hC0 hC hn ht1 hb hba
    have h1 : C' * |t| ≤ |C'| * |t| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg t)
    have h2 : (|C'| + C) * |t| ≤ Q * |t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · have hab' : a + ρ ≤ b := by
      rw [abs_of_nonneg (by linarith)] at hab; linarith
    obtain ⟨T, hT, hri, hrC⟩ := hC₀ b hb hab'
    have hΔ := H.lcs_delta_le hηm hC hn ht0 ht1 hεpos.le hε1 (hexp t ht₀' ht1) hb hst.2.1 hT
      hI1 hI2 hri
    rw [← hL₄, ← hA₄] at hΔ
    set S : ℝ := M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b with hS
    have hS0 : δ₀ ≤ S := by rw [hS]; linarith
    have hS0' : 0 ≤ S := by linarith
    have h3 : T * (L₄ + ε * A₄) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT hεA
    have h4' : 2 * C * K * ∫ p, |{p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)}.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) p| ∂M.ν ≤
        2 * C * K * (C₀' * S) :=
      mul_le_mul_of_nonneg_left
        (hrC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0')) (by positivity)
    have h5 : M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
        M.agentEU (payoffOnly s) b ≤ t * (2 * C * K * (C₀' * S)) := by
      refine hΔ.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) ht0
    have h7 : t * (2 * C * K * C₀') ≤ 1 / 2 := by
      have e2 : t * P = 2 * (t * (2 * C * K * C₀')) + t := by rw [hP]; ring
      linarith
    have h6 : t * (2 * C * K * (C₀' * S)) ≤ S / 2 := by
      have e : t * (2 * C * K * (C₀' * S)) = (t * (2 * C * K * C₀')) * S := by ring
      have h8 := mul_le_mul_of_nonneg_right h7 hS0'
      rw [e]
      linarith
    clear h4' h3 hΔ hri hrC hI1 hI2 hexp
    linarith

/-- **Domination in case A under a stable profile** (one-sided `lc_dominates_caseA'`). -/
lemma lcs_dominates_caseA (hRE : auxR1RouteE M s a) (hRI : auxR1RouteI M s a)
    {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C)
    (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h1 : 0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
    (h2 : ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 0)
    (h3 : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0)
    (h4 : ∫ p, η p * M.stableWeight s a q p ∂M.ν < 0) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  H.lc_dominates_caseA' hRE hRI (H.lcs_far_excluded hst hηm hC0 hC hn h4) hηm hC0 hC hn h1 h2 h3

/-- **Four-functional alternative in the model.** Under a stable profile, either a bounded
direction living on a good set raises the agent's utility at `a`, keeps the first-order condition,
lowers the principal's cost and has `∫ η·q/U'(s) < 0`, or the stable certificate holds. -/
lemma lcs_direction_or_certificate {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q) :
    (∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) ∧
      0 < ∫ p, η p * M.f p.1 p.2 a ∂M.ν ∧
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 0 ∧
      ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < 0 ∧
      ∫ p, η p * M.stableWeight s a q p ∂M.ν < 0) ∨
    M.StableCertificate s a q := by
  classical
  set E := auxR1Good M s a D with hEdef
  have hE : Monotone E := H.good_mono
  set mrs : ℝ → ℝ := fun x => SignalModel.auxGenMrs (M.auxR1Shadow a) s x with hmrs
  set w₂ : ℝ × Y → ℝ := fun p => M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a
    with hw₂def
  have hw₁ : ∀ n, IntegrableOn (fun p : ℝ × Y => M.f p.1 p.2 a) (E n) M.ν :=
    fun n => (H.hdens a H.haA).1.integrableOn
  have hw₂ : ∀ n, IntegrableOn w₂ (E n) M.ν := by
    intro n
    refine H.hreg.1.integrableOn.add ?_
    refine Integrable.bdd_mul (c := ((n : ℝ) + 1) ^ 2) (H.hdens a H.haA).1.restrict
      H.aemeas_kappa.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact H.good_kappa hp
  have hw₃ : ∀ n, IntegrableOn (fun p : ℝ × Y => mrs p.1 * M.f p.1 p.2 a) (E n) M.ν := by
    intro n
    refine Integrable.bdd_mul (c := (n : ℝ) + 1) (H.hdens a H.haA).1.restrict
      H.aemeas_mrs.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact hp.1.2.2.2.2.1
  have hw₄ : ∀ n, IntegrableOn (M.stableWeight s a q) (E n) M.ν :=
    fun n => H.lcs_weight_integrableOn hst n
  have hunpack : ∀ η ∈ auxGenTest M.ν E hE, ∃ C : ℝ, ∃ n : ℕ, AEStronglyMeasurable η M.ν ∧
      0 ≤ C ∧ (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ ∀ᵐ p ∂M.ν, p ∉ E n → η p = 0 := by
    rintro η ⟨hm, ⟨C, hC⟩, ⟨n, hn⟩⟩
    refine ⟨max C 0, n, hm, le_max_right _ _, ?_, hn⟩
    filter_upwards [hC] with p hp
    rw [← Real.norm_eq_abs]; exact hp.trans (le_max_left _ _)
  rcases aux_four_alternative hE H.good_null H.good_cover hw₁ hw₂ hw₃ hw₄ with
    ⟨η, hηT, h1, h2, h3, h4⟩ | ⟨ψ₁, ψ₂, ψ₃, ψ₄, hψ₁, hψ₃, hψ₄, hψ, hid⟩
  · obtain ⟨C, n, hm, hC0, hC, hn⟩ := hunpack η hηT
    refine Or.inl ⟨η, C, n, hm, hC0, hC, hn, h1, h2, ?_, h4⟩
    have e : (fun p : ℝ × Y => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p *
        M.f p.1 p.2 a) = fun p => η p * (mrs p.1 * M.f p.1 p.2 a) := by funext p; ring
    rw [e]; exact h3
  · exact Or.inr ⟨ψ₁, ψ₂, ψ₃, ψ₄, hψ₁, hψ₃, hψ₄, hψ, hid⟩

/-- A score at `a` that is a function of `x` alone contradicts `no16`. -/
lemma lcs_not_score {φ : ℝ → ℝ} (hφ : ∀ᵐ p ∂M.ν, M.fa p.1 p.2 a = φ p.1 * M.f p.1 p.2 a) :
    False := by
  apply H.no16
  refine ⟨φ, ?_⟩
  filter_upwards [hφ, H.support H.haA] with p hp hfp
  rw [hp, mul_div_assoc, div_self hfp.ne', mul_one]

/-- **Reading of the stable certificate.** With `ψ₄ = 0` it is a Farkas certificate on `Z = ∅`, so
(`coneCertificate_cases`, `no16`) the sharing is first best: `mrs ≡ α` a.e. With `ψ₄ > 0`,
`q/U'(s)` is spanned by `f_a`, `f_a' + κ f_a` and `mrs·f_a`. -/
lemma lcs_certificate_cases {q : ℝ × Y → ℝ} (hc : M.StableCertificate s a q) :
    (∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) ∨
    M.StableProfileSpanned s a q := by
  obtain ⟨ψ₁, ψ₂, ψ₃, ψ₄, hψ₁, hψ₃, hψ₄, hψ, hid⟩ := hc
  rcases hψ₄.lt_or_eq with h4 | h4
  · right
    have hs3 : -ψ₃ / ψ₄ ≤ 0 := by
      have := div_nonneg hψ₃ h4.le
      rw [neg_div]; linarith
    refine ⟨-ψ₁ / ψ₄, -ψ₂ / ψ₄, -ψ₃ / ψ₄, Or.inl ⟨div_nonneg (neg_nonneg.2 hψ₁) h4.le, hs3⟩, ?_⟩
    filter_upwards [hid] with p hp
    have e1 : ψ₄ * (-ψ₁ / ψ₄) = -ψ₁ := by field_simp
    have e2 : ψ₄ * (-ψ₂ / ψ₄) = -ψ₂ := by field_simp
    have e3 : ψ₄ * (-ψ₃ / ψ₄) = -ψ₃ := by field_simp
    have key : ψ₄ * (M.stableWeight s a q p - (-ψ₁ / ψ₄ * M.f p.1 p.2 a +
        -ψ₂ / ψ₄ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
        -ψ₃ / ψ₄ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a))) = 0 := by
      linear_combination hp - M.f p.1 p.2 a * e1 -
        (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) * e2 -
        (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) * e3
    exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left h4.ne')
  · left
    subst h4
    have hcone : M.ConeCertificate s a ∅ := by
      refine ⟨ψ₁, ψ₂, ψ₃, hψ₁, hψ₃, ?_, ?_, ?_⟩
      · rcases hψ with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd rfl h
      · filter_upwards [hid] with p hp _
        linarith
      · exact Filter.Eventually.of_forall fun p hp => absurd hp (Set.notMem_empty p)
    have hw₂Z : ¬ ∀ᵐ p ∂M.ν, p ∉ (∅ : Set (ℝ × Y)) →
        M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a = 0 := by
      intro h
      refine H.lcs_not_score (φ := fun x => -auxR1Kappa M s a x) ?_
      filter_upwards [h] with p hp
      have := hp (Set.notMem_empty p)
      linarith
    rcases H.coneCertificate_cases hw₂Z hcone with ⟨φ, hφ⟩ | ⟨α, -, hα, -⟩
    · exfalso
      refine H.lcs_not_score (φ := φ) ?_
      filter_upwards [hφ] with p hp
      exact hp (Set.notMem_empty p)
    · exact ⟨α, by filter_upwards [hα] with p hp; exact hp (Set.notMem_empty p)⟩

/-- **Global Borch under a stable profile.** If `mrs ≡ α` a.e. (then `α > 0` and `R > 0` by the
reference's `R_pos`), either a case-C direction (`∫ η f_a = 0`, `∫ η (f_a' + κ f_a) = 1`) with
`∫ η·q/U'(s) < 0` gives the domination (`lcz_dominates_caseC`), or `q/U'(s)` is spanned by `f_a`
and `f_a' + κ f_a`. -/
lemma lcs_borch_dominates_or_spanned (hRE : auxR1RouteE M s a) (hRI : auxR1RouteI M s a)
    {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q) {α : ℝ}
    (hα : ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) :
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) ∨
    M.StableProfileSpanned s a q := by
  classical
  obtain ⟨hαpos, hRpos⟩ := H.R_pos hα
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
  have hw₄ : ∀ n, IntegrableOn (M.stableWeight s a q) (E n) M.ν :=
    fun n => H.lcs_weight_integrableOn hst n
  rcases aux_four_alternative hE H.good_null H.good_cover hw₂ hw₁ hw₄ hw₄ with
    ⟨η, ⟨hm, ⟨C₁, hC₁⟩, ⟨n, hn⟩⟩, h1, h2, h3, -⟩ | ⟨ψ₁, ψ₂, ψ₃, ψ₄, hψ₁, hψ₃, hψ₄, hψ, hid⟩
  · left
    set C : ℝ := max C₁ 0 with hCdef
    have hC0 : 0 ≤ C := le_max_right _ _
    have hC : ∀ᵐ p ∂M.ν, |η p| ≤ C := by
      filter_upwards [hC₁] with p hp
      rw [← Real.norm_eq_abs]; exact hp.trans (le_max_left _ _)
    set c : ℝ := (∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν)⁻¹
      with hc
    have hcpos : 0 < c := inv_pos.2 h1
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
    have h1' : ∫ p, η' p * M.f p.1 p.2 a ∂M.ν = 0 := by
      rw [hint (fun p => M.f p.1 p.2 a), h2, mul_zero]
    have h2' : ∫ p, η' p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1 := by
      rw [hint (fun p => M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a), hc,
        inv_mul_cancel₀ h1.ne']
    have h4' : ∫ p, η' p * M.stableWeight s a q p ∂M.ν < 0 := by
      rw [hint]; exact mul_neg_of_pos_of_neg hcpos h3
    have hαη : ∀ᵐ p ∂M.ν, η' p ≠ 0 → SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α := by
      filter_upwards [hα] with p hp _; exact hp
    have hcC : 0 ≤ c * C := by positivity
    exact H.lcz_dominates_caseC hRE hRI hαpos hRpos hαη
      (H.lcs_far_excluded hst hm' hcC hC' hn' h4') hm' hcC hC' hn' h1' h2'
  · right
    by_cases h34 : ψ₃ + ψ₄ = 0
    · exfalso
      have hψ₃0 : ψ₃ = 0 := by linarith
      have hψ₄0 : ψ₄ = 0 := by linarith
      have hψ₁0 : ψ₁ ≠ 0 := by
        rcases hψ with h | h | h
        · exact h
        · exact absurd hψ₃0 h
        · exact absurd hψ₄0 h
      refine H.lcs_not_score (φ := fun x => -ψ₂ / ψ₁ - auxR1Kappa M s a x) ?_
      filter_upwards [hid] with p hp
      have hp' : ψ₁ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
          ψ₂ * M.f p.1 p.2 a + ψ₃ * M.stableWeight s a q p +
          ψ₄ * M.stableWeight s a q p = 0 := hp
      rw [hψ₃0, hψ₄0] at hp'
      have e : ψ₁ * (-ψ₂ / ψ₁) = -ψ₂ := by field_simp
      have key : ψ₁ * (M.fa p.1 p.2 a -
          (-ψ₂ / ψ₁ - auxR1Kappa M s a p.1) * M.f p.1 p.2 a) = 0 := by
        linear_combination hp' - M.f p.1 p.2 a * e
      exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hψ₁0)
    · refine ⟨-ψ₂ / (ψ₃ + ψ₄), -ψ₁ / (ψ₃ + ψ₄), 0,
        Or.inr ⟨div_nonneg (neg_nonneg.2 hψ₁) (by linarith), rfl⟩, ?_⟩
      filter_upwards [hid] with p hp
      have hp' : ψ₁ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
          ψ₂ * M.f p.1 p.2 a + ψ₃ * M.stableWeight s a q p +
          ψ₄ * M.stableWeight s a q p = 0 := hp
      have e1 : (ψ₃ + ψ₄) * (-ψ₂ / (ψ₃ + ψ₄)) = -ψ₂ := by field_simp
      have e2 : (ψ₃ + ψ₄) * (-ψ₁ / (ψ₃ + ψ₄)) = -ψ₁ := by field_simp
      have key : (ψ₃ + ψ₄) * (M.stableWeight s a q p - (-ψ₂ / (ψ₃ + ψ₄) * M.f p.1 p.2 a +
          -ψ₁ / (ψ₃ + ψ₄) * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
          0 * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a))) = 0 := by
        linear_combination hp' - M.f p.1 p.2 a * e1 -
          (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) * e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left h34)

/-- **Stable profile: domination or a spanned profile.** Case A of the four-functional
alternative dominates; the certificate is either global Borch (case C under the stable profile, or
a profile spanned by `f_a` and `f_a' + κ f_a`) or a spanned profile. -/
lemma lcs_dominates_or_spanned (hRE : auxR1RouteE M s a) (hRI : auxR1RouteI M s a)
    {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q) :
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) ∨
    M.StableProfileSpanned s a q := by
  rcases H.lcs_direction_or_certificate hst with
    ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3, h4⟩ | hc
  · exact Or.inl (H.lcs_dominates_caseA hRE hRI hst hm hC0 hC hn h1 h2 h3 h4)
  · rcases H.lcs_certificate_cases hc with ⟨α, hα⟩ | hsp
    · exact H.lcs_borch_dominates_or_spanned hRE hRI hst hα
    · exact Or.inr hsp

/-- **Payoff-only profiles in the residual.** If `q = φ(x)·f_a` and `q/U'(s)` is spanned, the
coefficient of `f_a' + κ f_a` vanishes (otherwise the score at `a` is a function of `x`, against
`no16`): what is left is a **modified Borch rule** `φ(x)/U'(s(x)) = γ₁ + γ₃·mrs(x)` a.e., with
`γ₁ ≥ 0 ≥ γ₃` or `γ₃ = 0`. -/
lemma lcs_spanned_payoffOnly {q : ℝ × Y → ℝ} {φ : ℝ → ℝ}
    (hqφ : ∀ᵐ p ∂M.ν, q p = φ p.1 * M.f p.1 p.2 a) (hsp : M.StableProfileSpanned s a q) :
    ∃ γ₁ γ₃ : ℝ, ((0 ≤ γ₁ ∧ γ₃ ≤ 0) ∨ γ₃ = 0) ∧
      ∀ᵐ p ∂M.ν, φ p.1 / deriv (fun w => M.H w a) (s p.1) =
        γ₁ + γ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 := by
  obtain ⟨γ₁, γ₂, γ₃, hsg, hγ⟩ := hsp
  by_cases hγ₂ : γ₂ = 0
  · refine ⟨γ₁, γ₃, hsg.imp id (fun h => h.2), ?_⟩
    filter_upwards [hγ, hqφ, H.support H.haA] with p hp hqp hfp
    simp only [stableWeight, hqp, hγ₂, zero_mul, add_zero] at hp
    have key : φ p.1 / deriv (fun w => M.H w a) (s p.1) * M.f p.1 p.2 a =
        (γ₁ + γ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) * M.f p.1 p.2 a := by
      rw [div_mul_eq_mul_div, hp]; ring
    exact mul_right_cancel₀ hfp.ne' key
  · exfalso
    refine H.lcs_not_score (φ := fun x => (φ x / deriv (fun w => M.H w a) (s x) - γ₁ -
      γ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s x) / γ₂ - auxR1Kappa M s a x) ?_
    filter_upwards [hγ, hqφ] with p hp hqp
    simp only [stableWeight, hqp] at hp
    have e1 : γ₂ * ((φ p.1 / deriv (fun w => M.H w a) (s p.1) - γ₁ -
        γ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) / γ₂) =
        φ p.1 / deriv (fun w => M.H w a) (s p.1) - γ₁ -
          γ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 := by
      field_simp
    have key : γ₂ * (M.fa p.1 p.2 a - ((φ p.1 / deriv (fun w => M.H w a) (s p.1) - γ₁ -
        γ₃ * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) / γ₂ - auxR1Kappa M s a p.1) *
          M.f p.1 p.2 a) = 0 := by
      linear_combination -hp - M.f p.1 p.2 a * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hγ₂)

/-- A stable profile that vanishes a.e. gives `TemptationSlackBounded`: in the residual
(`¬ TemptationSlackBounded`) every stable profile is non-trivial. -/
lemma lcs_temptationSlackBounded_of_zero {q : ℝ × Y → ℝ}
    (hst : M.TemptationProfileStable s a q) (hq : ∀ᵐ p ∂M.ν, q p = 0) :
    M.TemptationSlackBounded s a := by
  intro γ m ρ hγ hρ
  obtain ⟨-, C₀, hC₀⟩ := hst.2.2 γ m ρ hγ hρ
  refine ⟨C₀, fun b hb hab => ?_⟩
  obtain ⟨T, -, hri, hrC⟩ := hC₀ b hb hab
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + γ) m} with hB
  have heq : B.indicator (fun p => |deriv (fun w => M.H w b) (s p.1)| * M.f p.1 p.2 b) =ᵐ[M.ν]
      fun p => |B.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) p| := by
    filter_upwards [hq, H.support hb] with p hqp hfp
    by_cases hpB : p ∈ B
    · rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hpB, hqp, mul_zero, sub_zero, abs_mul,
        abs_of_pos hfp]
    · rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hpB, abs_zero]
  refine ⟨hri.abs.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  exact hrC

end AuxR1Setup

/-- **R1 from a stable temptation profile**: `RouteE`, `RouteI`, a stable profile `q` and no
stable certificate (no bound on the payoff, no `RouteF`, no `IntegratedTemptationBounded`). -/
lemma lcs_dominates (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hcert : ¬ M.StableCertificate s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  rcases H.lcs_direction_or_certificate hst with
    ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3, h4⟩ | hc
  · exact H.lcs_dominates_caseA hRE hRI hst hm hC0 hC hn h1 h2 h3 h4
  · exact absurd hc hcert

/-- **R1 from a stable temptation profile that is not spanned**: `RouteE`, `RouteI` and a stable
profile `q` whose `q/U'(s)` is not a.e. a combination of `f_a`, `f_a' + κ f_a` and `mrs·f_a`. -/
lemma lcs_dominates_of_notSpanned (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hsp : ¬ M.StableProfileSpanned s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  exact (H.lcs_dominates_or_spanned hRE hRI hst).resolve_right hsp

/-- In the residual (`¬ TemptationSlackBounded`) a stable profile does not vanish a.e. -/
lemma lcs_profile_nonzero (M : GeneralSignalModel Y) (hdens : M.Density)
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
    (hTS : ¬ M.TemptationSlackBounded s a)
    {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q) :
    ¬ ∀ᵐ p ∂M.ν, q p = 0 := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  exact fun hq => hTS (H.lcs_temptationSlackBounded_of_zero hst hq)

end GeneralSignalModel

end Papers.Holmstrom1979
