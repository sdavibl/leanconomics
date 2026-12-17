/-
`H79-R1` — the normal location family with the cliff utility: an example where the extra
hypotheses of `valuable_of_informative_of_payoffUI_of_majorant` hold together.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 16.14.

    f(x, y, b) = φ(x − b)  (normal density, mean `b`, variance 1),
    H(w, b) = −exp(−w) − (exp(b(1 − w)) − 2) / b  (`clH`, `H79R1CliffModel.lean`),
    A = (1, ∞),   G = id,   f_a(x, y, b) = (x − b)·φ(x − b).

What is proved, for **every** model whose fields are these (the signal space `Y` and the
measure `ν` are free, up to `ν.map Prod.fst = volume`):

* `PayoffUINear a` at every action `a` (`nm_payoffUI`);
* `∂H/∂w ≥ 0` at every action above `a` (`nm_mono`);
* `TemptationRatioMajorized s a` for **every** measurable `s` and every `a` (`nm_majorized`):
  the majorant is `exp(−s + (x−a)²/2) + exp((1 − s + x)²/2 − x²/2 + (x−a)²/2)`, from
  `b·m − b²/2 ≤ m²/2`;
* `R = ∫ G(x − s)·f_a > 0` for every **constant** contract `s ≡ k` (`nm_R_pos`; kept as an
  auxiliary fact: since 17/12 the corollary no longer asks `R ≠ 0`);
* `Density` (`nm_density`).

`nmModel` is one such model, with `Y = Unit`, and `nmModel_majorantBranch` collects the three
extra hypotheses of the corollary for it, for every measurable `s`.

What is **not** proved: the hypotheses of the reference itself (second best, interior band,
choice regularity, informativeness, …). So the example shows that the extra hypotheses are
compatible, not that the corollary applies to a second-best contract of this model.
-/
import HolmstromProofs.H79R1
import HolmstromProofs.H79R1CliffModel
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory Set Filter ProbabilityTheory

namespace HolmstromProofs.H79R1NormalModel

open Papers.Holmstrom1979 HolmstromProofs.H79R1CliffModel

/-! ### The normal density -/

/-- The normalizing constant `1/√(2π)`. -/
noncomputable def nmC : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma nmC_pos : 0 < nmC := by unfold nmC; positivity

/-- The normal density with mean `b` and variance `1`, at `x`. -/
noncomputable def nmPhi (b x : ℝ) : ℝ := gaussianPDFReal b 1 x

lemma nmPhi_eq (b x : ℝ) : nmPhi b x = nmC * Real.exp (-(x - b) ^ 2 / 2) := by
  simp only [nmPhi, nmC, gaussianPDFReal, NNReal.coe_one, mul_one]

lemma nmPhi_pos (b x : ℝ) : 0 < nmPhi b x := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma nmPhi_sub (b x : ℝ) : nmPhi 0 (x - b) = nmPhi b x := by
  unfold nmPhi
  rw [gaussianPDFReal_sub, zero_add]

lemma continuous_nmPhi (b : ℝ) : Continuous (nmPhi b) := by
  have e : nmPhi b = fun x => nmC * Real.exp (-(x - b) ^ 2 / 2) := funext (nmPhi_eq b)
  rw [e]
  fun_prop

lemma nm_integrable_mul_phi (b : ℝ) : Integrable (fun x => x * nmPhi b x) := by
  have h1 : Integrable (fun t : ℝ => t * Real.exp (-(1 / 2) * t ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (((h1.comp_sub_right b).const_mul nmC).add
    ((h0.comp_sub_right b).const_mul (nmC * b))).congr (ae_of_all _ fun x => ?_)
  show nmC * ((x - b) * Real.exp (-(1 / 2) * (x - b) ^ 2)) +
      nmC * b * Real.exp (-(1 / 2) * (x - b) ^ 2) = x * nmPhi b x
  rw [nmPhi_eq, show -(x - b) ^ 2 / 2 = -(1 / 2) * (x - b) ^ 2 by ring]
  ring

lemma nm_integrable_sq_phi : Integrable (fun t => t ^ 2 * nmPhi 0 t) := by
  have h2 : Integrable (fun t : ℝ => t ^ (2 : ℝ) * Real.exp (-(1 / 2) * t ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by norm_num)
  refine (h2.const_mul nmC).congr (ae_of_all _ fun t => ?_)
  show nmC * (t ^ (2 : ℝ) * Real.exp (-(1 / 2) * t ^ 2)) = t ^ 2 * nmPhi 0 t
  rw [Real.rpow_two, nmPhi_eq, show -(t - 0) ^ 2 / 2 = -(1 / 2) * t ^ 2 by ring]
  ring

/-- The mean of the standard normal is `0`. -/
lemma nm_integral_mul_phi_zero : ∫ t, t * nmPhi 0 t = 0 := by
  have h := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  calc ∫ t, t * nmPhi 0 t = ∫ t, gaussianPDFReal 0 1 t • t := by
        congr 1
        funext t
        rw [smul_eq_mul, mul_comm]
        rfl
    _ = 0 := h

/-- The variance of the standard normal is positive. -/
lemma nm_V_pos : 0 < ∫ t, t ^ 2 * nmPhi 0 t := by
  rw [integral_pos_iff_support_of_nonneg
    (fun t => mul_nonneg (sq_nonneg t) (nmPhi_pos 0 t).le) nm_integrable_sq_phi]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t => t ^ 2 * nmPhi 0 t) := fun t ht =>
    mul_ne_zero (pow_ne_zero 2 (ne_of_gt ht)) (nmPhi_pos 0 t).ne'
  exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hsub)

/-! ### The two pointwise bounds -/

/-- **The temptation ratio is majorized.** With `∂H/∂w = exp(−w) + exp(b(1 − w))`,
`|∂H/∂w(w, b)|·φ(x − b) ≤ K·φ(x − a)` for every `b`, with `K` free of `b`. -/
lemma nm_ratio_le (a b w x : ℝ) :
    (Real.exp (-w) + Real.exp (b * (1 - w))) * nmPhi b x ≤
      (Real.exp (-w + (x - a) ^ 2 / 2) +
        Real.exp ((1 - w + x) ^ 2 / 2 - x ^ 2 / 2 + (x - a) ^ 2 / 2)) * nmPhi a x := by
  rw [nmPhi_eq, nmPhi_eq]
  have e1 : Real.exp (-w) * Real.exp (-(x - b) ^ 2 / 2) ≤
      Real.exp (-w + (x - a) ^ 2 / 2) * Real.exp (-(x - a) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (x - b)]
  have e2 : Real.exp (b * (1 - w)) * Real.exp (-(x - b) ^ 2 / 2) ≤
      Real.exp ((1 - w + x) ^ 2 / 2 - x ^ 2 / 2 + (x - a) ^ 2 / 2) *
        Real.exp (-(x - a) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (b - (1 - w + x))]
  calc (Real.exp (-w) + Real.exp (b * (1 - w))) * (nmC * Real.exp (-(x - b) ^ 2 / 2))
      = nmC * (Real.exp (-w) * Real.exp (-(x - b) ^ 2 / 2) +
          Real.exp (b * (1 - w)) * Real.exp (-(x - b) ^ 2 / 2)) := by ring
    _ ≤ nmC * (Real.exp (-w + (x - a) ^ 2 / 2) * Real.exp (-(x - a) ^ 2 / 2) +
          Real.exp ((1 - w + x) ^ 2 / 2 - x ^ 2 / 2 + (x - a) ^ 2 / 2) *
            Real.exp (-(x - a) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) nmC_pos.le
    _ = _ := by ring

/-- **The payoff tail.** For `|b − a| < 1` and `N' > 0`,
`max(|x| − (N' + |a| + 1), 0) ≤ (x − b)²/N'`. -/
lemma nm_tail_le {a b N' : ℝ} (hN' : 0 < N') (hba : |b - a| < 1) (x : ℝ) :
    max (|x| - (N' + |a| + 1)) 0 ≤ 1 / N' * (x - b) ^ 2 := by
  have hu := abs_sub_abs_le_abs_sub x b
  have hb := abs_sub_abs_le_abs_sub b a
  have hR : 0 ≤ 1 / N' * (x - b) ^ 2 := by positivity
  rcases le_total (|x| - (N' + |a| + 1)) 0 with h | h
  · rw [max_eq_right h]
    exact hR
  · rw [max_eq_left h, ← sq_abs (x - b), div_mul_eq_mul_div, one_mul, le_div_iff₀ hN']
    have h1 : |x| - (N' + |a| + 1) ≤ |x - b| - N' := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hN'.le, sq_nonneg (|x - b| - N' / 2),
      sq_nonneg N']

/-! ### Every model with these fields -/

variable {Y : Type*} [MeasurableSpace Y] {M : GeneralSignalModel Y}

lemma nm_integral_fst (hν : M.ν.map Prod.fst = volume) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) : ∫ p, g p.1 ∂M.ν = ∫ x, g x := by
  rw [← integral_map measurable_fst.aemeasurable (by rw [hν]; exact hg), hν]

lemma nm_integrable_fst (hν : M.ν.map Prod.fst = volume) {g : ℝ → ℝ}
    (hg : Integrable g volume) : Integrable (fun p : ℝ × Y => g p.1) M.ν :=
  (integrable_map_measure (by rw [hν]; exact hg.aestronglyMeasurable)
    measurable_fst.aemeasurable).1 (by rw [hν]; exact hg)

/-- `f(·, b)` is a density at every action. -/
lemma nm_density (hf : M.f = fun x _ b => nmPhi b x) (hν : M.ν.map Prod.fst = volume) :
    M.Density := by
  intro b _
  simp only [hf]
  exact ⟨nm_integrable_fst hν (g := nmPhi b) (integrable_gaussianPDFReal b 1),
    (nm_integral_fst hν (g := nmPhi b) (continuous_nmPhi b).aestronglyMeasurable).trans
      (integral_gaussianPDFReal_eq_one b one_ne_zero)⟩

/-- The utility is nondecreasing in the wage at every action of `A`. -/
lemma nm_mono (hA : M.A = Ioi 1) (hH : M.H = clH) (a : ℝ) :
    ∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w := by
  intro b hb _ w
  rw [hA] at hb
  have hb1 : (1 : ℝ) < b := hb
  rw [hH, (clH_hasDerivAt_w (show b ≠ 0 by positivity) w).deriv]
  positivity

/-- **The temptation ratio has a measurable majorant**, for every measurable contract. -/
lemma nm_majorized (hA : M.A = Ioi 1) (hH : M.H = clH) (hf : M.f = fun x _ b => nmPhi b x)
    {s : ℝ → ℝ} (hs : Measurable s) (a : ℝ) : M.TemptationRatioMajorized s a := by
  refine ⟨fun p => Real.exp (-s p.1 + (p.1 - a) ^ 2 / 2) +
      Real.exp ((1 - s p.1 + p.1) ^ 2 / 2 - p.1 ^ 2 / 2 + (p.1 - a) ^ 2 / 2), ?_, ?_⟩
  · have h1 : Measurable (fun p : ℝ × Y => s p.1) := hs.comp measurable_fst
    have h2 : Measurable (fun p : ℝ × Y => p.1) := measurable_fst
    fun_prop
  · intro b hb _
    refine Eventually.of_forall fun p => ?_
    rw [hA] at hb
    have hb1 : (1 : ℝ) < b := hb
    rw [hH, (clH_hasDerivAt_w (show b ≠ 0 by positivity) (s p.1)).deriv,
      abs_of_pos (by positivity), hf]
    exact nm_ratio_le a b (s p.1) p.1

/-- **The payoff is uniformly integrable near every action.** -/
lemma nm_payoffUI (hf : M.f = fun x _ b => nmPhi b x) (hν : M.ν.map Prod.fst = volume)
    (a : ℝ) : M.PayoffUINear a := by
  set V : ℝ := ∫ t, t ^ 2 * nmPhi 0 t with hVdef
  have hV0 : 0 ≤ V := integral_nonneg fun t => mul_nonneg (sq_nonneg t) (nmPhi_pos 0 t).le
  refine ⟨1, one_pos, fun b _ _ => ?_, fun ε hε => ?_⟩
  · simp only [hf]
    exact nm_integrable_fst hν (g := fun x => x * nmPhi b x) (nm_integrable_mul_phi b)
  · set N' : ℝ := V / ε + 1 with hN'def
    have hN' : 0 < N' := by positivity
    refine ⟨N' + |a| + 1, fun b _ hba => ?_⟩
    simp only [hf]
    have hmeas : AEStronglyMeasurable (fun x => max (|x| - (N' + |a| + 1)) 0 * nmPhi b x)
        volume :=
      (((continuous_abs.sub continuous_const).max continuous_const).mul
        (continuous_nmPhi b)).aestronglyMeasurable
    rw [show (∫ p, max (|p.1| - (N' + |a| + 1)) 0 * nmPhi b p.1 ∂M.ν) =
        ∫ x, max (|x| - (N' + |a| + 1)) 0 * nmPhi b x from nm_integral_fst hν hmeas]
    have hsq : Integrable (fun x => (x - b) ^ 2 * nmPhi b x) :=
      (nm_integrable_sq_phi.comp_sub_right b).congr (ae_of_all _ fun x => by
        show (x - b) ^ 2 * nmPhi 0 (x - b) = (x - b) ^ 2 * nmPhi b x
        rw [nmPhi_sub])
    have hshift : ∫ x, (x - b) ^ 2 * nmPhi b x = V := by
      calc ∫ x, (x - b) ^ 2 * nmPhi b x = ∫ x, (fun t => t ^ 2 * nmPhi 0 t) (x - b) := by
            simp only [nmPhi_sub]
        _ = V := integral_sub_right_eq_self (fun t => t ^ 2 * nmPhi 0 t) b
    have hεV : V / N' ≤ ε := by
      rw [div_le_iff₀ hN', hN'def, mul_add, mul_one]
      have e : ε * (V / ε) = V := by field_simp
      linarith
    calc ∫ x, max (|x| - (N' + |a| + 1)) 0 * nmPhi b x
        ≤ ∫ x, 1 / N' * ((x - b) ^ 2 * nmPhi b x) :=
          integral_mono_of_nonneg
            (ae_of_all _ fun x => mul_nonneg (le_max_right _ _) (nmPhi_pos b x).le)
            (hsq.const_mul (1 / N'))
            (ae_of_all _ fun x => by
              show max (|x| - (N' + |a| + 1)) 0 * nmPhi b x ≤
                1 / N' * ((x - b) ^ 2 * nmPhi b x)
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (nm_tail_le hN' hba x) (nmPhi_pos b x).le)
      _ = V / N' := by rw [integral_const_mul, hshift]; ring
      _ ≤ ε := hεV

/-- **`R > 0` for every constant contract**, with `G = id` and `f_a = (x − b)·φ(x − b)`:
`R = ∫ (x − k)(x − a)φ(x − a) = Var + (a − k)·0 > 0`. -/
lemma nm_R_pos (hν : M.ν.map Prod.fst = volume)
    (hG : M.G = id) (hfa : M.fa = fun x _ b => (x - b) * nmPhi b x) (a k : ℝ) :
    0 < ∫ p, M.G (p.1 - (fun _ : ℝ => k) p.1) * M.fa p.1 p.2 a ∂M.ν := by
  simp only [hG, hfa, id_eq]
  have hmeas : AEStronglyMeasurable (fun x => (x - k) * ((x - a) * nmPhi a x)) volume :=
    (((continuous_id.sub continuous_const).mul
      ((continuous_id.sub continuous_const).mul (continuous_nmPhi a)))).aestronglyMeasurable
  rw [show (∫ p, (p.1 - k) * ((p.1 - a) * nmPhi a p.1) ∂M.ν) =
      ∫ x, (x - k) * ((x - a) * nmPhi a x) from nm_integral_fst hν hmeas]
  have hsq : Integrable (fun x => (x - a) ^ 2 * nmPhi a x) :=
    (nm_integrable_sq_phi.comp_sub_right a).congr (ae_of_all _ fun x => by
      show (x - a) ^ 2 * nmPhi 0 (x - a) = (x - a) ^ 2 * nmPhi a x
      rw [nmPhi_sub])
  have hlin : Integrable (fun x => (x - a) * nmPhi a x) :=
    ((nm_integrable_mul_phi 0).comp_sub_right a).congr (ae_of_all _ fun x => by
      show (x - a) * nmPhi 0 (x - a) = (x - a) * nmPhi a x
      rw [nmPhi_sub])
  have hsplit : (fun x => (x - k) * ((x - a) * nmPhi a x)) =
      fun x => (x - a) ^ 2 * nmPhi a x + (a - k) * ((x - a) * nmPhi a x) := by
    funext x
    ring
  have h0 : ∫ x, (x - a) * nmPhi a x = 0 := by
    calc ∫ x, (x - a) * nmPhi a x = ∫ x, (fun t => t * nmPhi 0 t) (x - a) := by
          simp only [nmPhi_sub]
      _ = ∫ t, t * nmPhi 0 t := integral_sub_right_eq_self (fun t => t * nmPhi 0 t) a
      _ = 0 := nm_integral_mul_phi_zero
  have h2 : ∫ x, (x - a) ^ 2 * nmPhi a x = ∫ t, t ^ 2 * nmPhi 0 t := by
    calc ∫ x, (x - a) ^ 2 * nmPhi a x = ∫ x, (fun t => t ^ 2 * nmPhi 0 t) (x - a) := by
          simp only [nmPhi_sub]
      _ = ∫ t, t ^ 2 * nmPhi 0 t := integral_sub_right_eq_self (fun t => t ^ 2 * nmPhi 0 t) a
  rw [hsplit, integral_add hsq (hlin.const_mul _), integral_const_mul, h0, mul_zero, add_zero,
    h2]
  exact nm_V_pos

/-! ### A concrete model -/

/-- The normal location family with the cliff utility, signal space `Unit`. -/
noncomputable def nmModel : GeneralSignalModel Unit where
  A := Ioi 1
  ν := (volume : Measure ℝ).prod (Measure.dirac ())
  H := clH
  G := id
  f := fun x _ b => nmPhi b x
  fa := fun x _ b => (x - b) * nmPhi b x
  faa := fun x _ b => ((x - b) ^ 2 - 1) * nmPhi b x
  c := 0
  d := 0
  Hbar := 0

lemma nmModel_map_fst : nmModel.ν.map Prod.fst = volume := by
  show ((volume : Measure ℝ).prod (Measure.dirac ())).map Prod.fst = volume
  rw [Measure.map_fst_prod]
  simp

lemma nmModel_density : nmModel.Density := nm_density rfl nmModel_map_fst

lemma nmModel_agentRiskAverse : nmModel.AgentRiskAverse := clModel_agentRiskAverse rfl rfl

lemma nmModel_marginalDisutilityPos : nmModel.MarginalDisutilityPos :=
  clModel_marginalDisutilityPos rfl rfl

lemma nmModel_isPreconnected : IsPreconnected nmModel.A := clModel_isPreconnected rfl

lemma nmModel_principalConcave : nmModel.PrincipalConcave := by
  have hd : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun _ => deriv_id _
  refine ⟨differentiable_id, ?_, fun w => ?_⟩
  · show Differentiable ℝ (deriv (id : ℝ → ℝ))
    rw [hd]
    exact differentiable_const _
  · show deriv (deriv (id : ℝ → ℝ)) w ≤ 0
    rw [hd, deriv_const]

lemma nmModel_principalMarginalUtilityPos : nmModel.PrincipalMarginalUtilityPos :=
  ae_of_all _ fun p t _ => by
    show 0 < deriv (id : ℝ → ℝ) (p.1 - t)
    rw [deriv_id]
    exact one_pos

/-- **The three extra hypotheses of `valuable_of_informative_of_payoffUI_of_majorant` hold
together** in `nmModel`, at every action `a` and for every measurable contract `s`. (Until 17/12
the corollary also asked `R ≠ 0`, which is proved here only for constant contracts, `nm_R_pos`;
this statement then fixed `s ≡ k`.) -/
theorem nmModel_majorantBranch (a : ℝ) {s : ℝ → ℝ} (hs : Measurable s) :
    nmModel.PayoffUINear a ∧
      (∀ b ∈ nmModel.A, a < b → ∀ w, 0 ≤ deriv (fun w => nmModel.H w b) w) ∧
      nmModel.TemptationRatioMajorized s a :=
  ⟨nm_payoffUI rfl nmModel_map_fst a, nm_mono rfl rfl a, nm_majorized rfl rfl rfl hs a⟩

end HolmstromProofs.H79R1NormalModel
