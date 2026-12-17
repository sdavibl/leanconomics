/-
`H79-R1` — a model where the extra hypotheses of
`valuable_of_informative_of_routeFacts_of_majorant` hold while the payoff is **not** uniformly
integrable near the action: the gain of that corollary over
`valuable_of_informative_of_payoffUI_of_majorant` is real.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 19.

    payoff on (0, ∞):  f(x, b) = (1 − τ)·e^{−x} + τ²·e^{−τx},   τ = (b − 2)²,
    A = (1, 3),   a = 2,   s ≡ 2,   H = clH (`H79R1CliffModel.lean`),   G(z) = −e^{−z}.

At `b = 2` the density is `e^{−x}`. At `b ≠ 2` a mass `τ` escapes to the mean `1/τ`, so the
expected payoff jumps by `1` and the payoff is not uniformly integrable near `2`. What is proved:

* `¬ PayoffUINear 2` (`esModel_not_payoffUI`);
* `RouteE` (the agent's expected utility at `s ≡ 2` is `clH(2, b)`, continuous) and `RouteI`
  (the principal's utility `−e^{2−x}` is bounded on `x > 0`);
* `∂H/∂w ≥ 0` at every action and `TemptationRatioMajorized` with the majorant `2(1 + e^x)`;
* the third witness of `RouteEIWitness` (bounded utility near `2`, integrable principal): the
  gain goes through that witness, as `notas/H79R1-gap-farActions.md`, section 19, explains.

What is **not** proved: the hypotheses of the reference (second best, quadratic growth, `F_a ≤ 0`,
…). With a constant contract the agent picks the lowest action, so `(s, 2)` is not a second-best
pair of this model, and `F_a ≤ 0` fails (the escaping mass moves down as `b` grows past `2`). The
example shows that the extra hypotheses are compatible without a uniformly integrable payoff, not
that the corollary applies to a second-best contract of this model.
-/
import HolmstromProofs.H79R1NormalModel
import HolmstromProofs.H79R1RouteFacts

open MeasureTheory Set Filter

namespace HolmstromProofs.H79R1EscapeModel

open Papers.Holmstrom1979 HolmstromProofs.H79R1CliffModel

/-! ### The density -/

/-- The payoff density at the action `b`: `(1 − τ)·e^{−x} + τ²·e^{−τx}` with `τ = (b − 2)²`. -/
noncomputable def esF (b x : ℝ) : ℝ :=
  (1 - (b - 2) ^ 2) * Real.exp (-x) + ((b - 2) ^ 2) ^ 2 * Real.exp (-(b - 2) ^ 2 * x)

lemma continuous_esF (b : ℝ) : Continuous (esF b) := by
  unfold esF
  fun_prop

lemma esF_two (x : ℝ) : esF 2 x = Real.exp (-x) := by
  simp [esF]

lemma es_tau {b : ℝ} (hb : b ∈ Ioo (1 : ℝ) 3) : (b - 2) ^ 2 < 1 := by
  nlinarith [hb.1, hb.2]

lemma esF_nonneg {b : ℝ} (hb : b ∈ Ioo (1 : ℝ) 3) (x : ℝ) : 0 ≤ esF b x := by
  have h := es_tau hb
  unfold esF
  exact add_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
    (mul_nonneg (by positivity) (Real.exp_pos _).le)

/-- The escaping component is below the density. -/
lemma esF_ge {b : ℝ} (hb : b ∈ Ioo (1 : ℝ) 3) (x : ℝ) :
    ((b - 2) ^ 2) ^ 2 * Real.exp (-(b - 2) ^ 2 * x) ≤ esF b x := by
  have h := es_tau hb
  unfold esF
  have : 0 ≤ (1 - (b - 2) ^ 2) * Real.exp (-x) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

/-- On `x ≥ 0` the density is at most `e^{−x} + 1`. -/
lemma esF_le {b : ℝ} (hb : b ∈ Ioo (1 : ℝ) 3) {x : ℝ} (hx : 0 ≤ x) :
    esF b x ≤ Real.exp (-x) + 1 := by
  have h := es_tau hb
  unfold esF
  set τ : ℝ := (b - 2) ^ 2 with hτ
  have hτ0 : 0 ≤ τ := sq_nonneg _
  have h1 : (1 - τ) * Real.exp (-x) ≤ Real.exp (-x) := by
    nlinarith [Real.exp_pos (-x)]
  have h2 : Real.exp (-τ * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h3 : τ ^ 2 ≤ 1 := by nlinarith
  have h4 : τ ^ 2 * Real.exp (-τ * x) ≤ 1 := by
    nlinarith [Real.exp_pos (-τ * x), sq_nonneg τ]
  linarith

lemma esF_integrableOn (b : ℝ) : IntegrableOn (esF b) (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  have h2 : IntegrableOn (fun x : ℝ => ((b - 2) ^ 2) ^ 2 * Real.exp (-(b - 2) ^ 2 * x))
      (Ioi 0) := by
    by_cases hτ : (b - 2) ^ 2 = 0
    · simp [hτ]
    · exact (exp_neg_integrableOn_Ioi 0
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hτ))).const_mul _
  exact (h1.const_mul (1 - (b - 2) ^ 2)).add h2

lemma esF_integral (b : ℝ) : ∫ x in Ioi 0, esF b x = 1 := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  by_cases hτ : (b - 2) ^ 2 = 0
  · calc ∫ x in Ioi 0, esF b x = ∫ x in Ioi 0, Real.exp (-x) := by
          congr 1
          funext x
          simp [esF, hτ]
      _ = 1 := integral_exp_neg_Ioi_zero
  · have hτpos : 0 < (b - 2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hτ)
    have h2 : IntegrableOn (fun x : ℝ => ((b - 2) ^ 2) ^ 2 * Real.exp (-(b - 2) ^ 2 * x))
        (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hτpos).const_mul _
    unfold esF
    rw [integral_add (h1.const_mul _) h2, integral_const_mul, integral_const_mul,
      integral_exp_neg_Ioi_zero, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
    field_simp
    ring

/-! ### The model -/

/-- The escape model, signal space `Unit`, payoff on `(0, ∞)`. -/
noncomputable def esModel : GeneralSignalModel Unit where
  A := Ioo 1 3
  ν := (volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac ())
  H := clH
  G := fun z => -Real.exp (-z)
  f := fun x _ b => esF b x
  fa := fun x _ b => deriv (fun b' => esF b' x) b
  faa := fun x _ b => deriv (fun b' => deriv (fun b'' => esF b'' x) b') b
  c := 0
  d := 2
  Hbar := 0

lemma esModel_map_fst : esModel.ν.map Prod.fst = volume.restrict (Ioi 0) := by
  show ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac ())).map Prod.fst = _
  rw [Measure.map_fst_prod]
  simp

lemma es_integral_fst {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    ∫ p, g p.1 ∂esModel.ν = ∫ x in Ioi 0, g x := by
  rw [← integral_map measurable_fst.aemeasurable (by rw [esModel_map_fst]; exact hg),
    esModel_map_fst]

lemma es_integrable_fst {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Integrable (fun p : ℝ × Unit => g p.1) esModel.ν :=
  (integrable_map_measure (by rw [esModel_map_fst]; exact hg.aestronglyMeasurable)
    measurable_fst.aemeasurable).1 (by rw [esModel_map_fst]; exact hg)

lemma es_integrableOn_of {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (h : Integrable (fun p : ℝ × Unit => g p.1) esModel.ν) : IntegrableOn g (Ioi 0) := by
  have := (integrable_map_measure (by rw [esModel_map_fst]; exact hg)
    measurable_fst.aemeasurable).2 h
  rwa [esModel_map_fst] at this

lemma es_ae_pos : ∀ᵐ p ∂esModel.ν, 0 < p.1 := by
  have h : ∀ᵐ x ∂(esModel.ν.map Prod.fst), 0 < x := by
    rw [esModel_map_fst]
    exact ae_restrict_mem measurableSet_Ioi
  exact ae_of_ae_map measurable_fst.aemeasurable h

lemma esModel_density : esModel.Density := fun b _ =>
  ⟨es_integrable_fst (esF_integrableOn b),
    (es_integral_fst (continuous_esF b).aestronglyMeasurable).trans (esF_integral b)⟩

/-! ### The payoff is not uniformly integrable near `2` -/

/-- **The payoff is not uniformly integrable near `2`.** At `b = 2 + 1/m` the escaping mass
`τ = 1/m²` sits beyond `m²` with weight `e^{−1}`, and there the tail `max(|x| − N, 0)` is at
least `m²/2`; so the tail integral is at least `e^{−1}/2 > 1/10`, whatever `N`. -/
theorem esModel_not_payoffUI : ¬ esModel.PayoffUINear 2 := by
  rintro ⟨r, hr, hint, hUI⟩
  obtain ⟨N, hN⟩ := hUI (1 / 10) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / r) (2 * |N| + 2))
  have hm1 : 1 / r < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm2 : 2 * |N| + 2 < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hN0 := abs_nonneg N
  have hmpos : (0 : ℝ) < m := by linarith
  set δ : ℝ := 1 / (m : ℝ) with hδ
  have hδpos : 0 < δ := by positivity
  have hδr : δ < r := by
    rw [hδ, div_lt_iff₀ hmpos]
    rw [div_lt_iff₀ hr] at hm1
    linarith
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_iff₀ hmpos]
    linarith
  set b : ℝ := 2 + δ with hb
  have hbA : b ∈ Ioo (1 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have hba : |b - 2| < r := by
    rw [show b - 2 = δ by rw [hb]; ring, abs_of_pos hδpos]
    exact hδr
  set g : ℝ → ℝ := fun x => max (|x| - N) 0 * esF b x with hg
  have hgc : Continuous g :=
    ((continuous_abs.sub continuous_const).max continuous_const).mul (continuous_esF b)
  have h : ∫ x in Ioi 0, g x ≤ 1 / 10 := by
    rw [← es_integral_fst hgc.aestronglyMeasurable]
    exact hN b hbA hba
  -- integrability of the tail on `(0, ∞)`, from the first moment
  have hxi : IntegrableOn (fun x => x * esF b x) (Ioi 0) :=
    es_integrableOn_of (continuous_id.mul (continuous_esF b)).aestronglyMeasurable
      (hint b hbA hba)
  have hgi : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' (hxi.norm.add ((esF_integrableOn b).const_mul |N|))
      hgc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hF := esF_nonneg hbA x
    have hx0 : (0 : ℝ) < x := hx
    show ‖max (|x| - N) 0 * esF b x‖ ≤ ‖x * esF b x‖ + |N| * esF b x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) hF),
      abs_mul, abs_of_nonneg hF]
    have hmx : max (|x| - N) 0 ≤ |x| + |N| :=
      max_le (by linarith [neg_abs_le N]) (by positivity)
    nlinarith
  -- the escaping mass beyond `m²`
  set τ : ℝ := (b - 2) ^ 2 with hτ
  have hτm : τ * (m : ℝ) ^ 2 = 1 := by
    rw [hτ, show b - 2 = δ by rw [hb]; ring, hδ]
    field_simp
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτpos : 0 < τ := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith [sq_nonneg (m : ℝ)]
  set N₁ : ℝ := (m : ℝ) ^ 2 / 2 with hN₁
  have hm2' : (2 : ℝ) ≤ m := by linarith
  have hN₁m : (m : ℝ) ≤ N₁ := by rw [hN₁]; nlinarith
  have hlow : ∀ x ∈ Ioi ((m : ℝ) ^ 2), N₁ * τ ^ 2 * Real.exp (-τ * x) ≤ g x := by
    intro x hx
    have hx' : (m : ℝ) ^ 2 < x := hx
    have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hx'
    have hmax : N₁ ≤ max (|x| - N) 0 := by
      refine le_trans ?_ (le_max_left _ _)
      rw [abs_of_pos hxpos]
      have : N ≤ |N| := le_abs_self N
      have : (m : ℝ) ^ 2 = 2 * N₁ := by rw [hN₁]; ring
      linarith
    have hF := esF_ge hbA x
    rw [← hτ] at hF
    have hN₁0 : 0 ≤ N₁ := by positivity
    calc N₁ * τ ^ 2 * Real.exp (-τ * x) = N₁ * (τ ^ 2 * Real.exp (-τ * x)) := by ring
      _ ≤ max (|x| - N) 0 * esF b x :=
          mul_le_mul hmax hF (by positivity) (le_max_right _ _)
  have hI : ∫ x in Ioi ((m : ℝ) ^ 2), N₁ * τ ^ 2 * Real.exp (-τ * x) = Real.exp (-1) / 2 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _,
      show -τ * (m : ℝ) ^ 2 = -1 by linarith, hN₁]
    have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
    have hτ' : τ = 1 / (m : ℝ) ^ 2 := by
      field_simp
      linarith
    rw [hτ']
    field_simp
  have hmono : ∫ x in Ioi ((m : ℝ) ^ 2), N₁ * τ ^ 2 * Real.exp (-τ * x) ≤
      ∫ x in Ioi 0, g x := by
    calc ∫ x in Ioi ((m : ℝ) ^ 2), N₁ * τ ^ 2 * Real.exp (-τ * x)
        ≤ ∫ x in Ioi ((m : ℝ) ^ 2), g x :=
          setIntegral_mono_on ((exp_neg_integrableOn_Ioi _ hτpos).const_mul _)
            (hgi.mono_set (Ioi_subset_Ioi (by positivity))) measurableSet_Ioi hlow
      _ ≤ ∫ x in Ioi 0, g x := by
          refine setIntegral_mono_set hgi ?_
            (Ioi_subset_Ioi (by positivity)).eventuallyLE
          filter_upwards with x
          exact mul_nonneg (le_max_right _ _) (esF_nonneg hbA x)
  have he : (1 : ℝ) / 5 < Real.exp (-1) := by
    have h9 := Real.exp_one_lt_d9
    have hpos := Real.exp_pos 1
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) hpos]
    linarith
  linarith

/-! ### The extra hypotheses of the corollary -/

lemma es_agentEU (b : ℝ) :
    esModel.agentEU (payoffOnly fun _ => (2 : ℝ)) b = clH 2 b := by
  show ∫ p, clH 2 b * esF b p.1 ∂esModel.ν = clH 2 b
  rw [integral_const_mul, es_integral_fst (continuous_esF b).aestronglyMeasurable,
    esF_integral b, mul_one]

/-- **`RouteE`**: at the constant contract, the agent's expected utility is `clH(2, b)` on `A`,
continuous in `b`. -/
lemma esModel_routeE : esModel.auxR1RouteE (fun _ => (2 : ℝ)) 2 := by
  refine ⟨1, one_pos, fun b hb _ _ => ?_⟩
  refine ContinuousWithinAt.upperSemicontinuousWithinAt ?_
  have hb0 : b ≠ 0 := by
    have : (1 : ℝ) < b := hb.1
    positivity
  have hc : ContinuousAt (fun b => clH 2 b) b := by
    unfold clH
    exact continuousAt_const.sub
      ((by fun_prop : ContinuousAt (fun b : ℝ => Real.exp (b * (1 - 2)) - 2) b).div
        continuousAt_id hb0)
  exact hc.continuousWithinAt.congr (fun y _ => es_agentEU y) (es_agentEU b)

/-- The principal's utility `−e^{2 − x}·f(x, b)` is integrable at every action. -/
lemma esModel_principalIntegrableNear :
    esModel.PrincipalIntegrableNear (fun _ => (2 : ℝ)) 2 := by
  refine ⟨1, one_pos, fun b hb _ => ?_⟩
  have hbA : b ∈ Ioo (1 : ℝ) 3 := hb
  show Integrable (fun p : ℝ × Unit => -Real.exp (-(p.1 - 2)) * esF b p.1) esModel.ν
  refine Integrable.mono' ((es_integrable_fst (esF_integrableOn b)).const_mul (Real.exp 2))
    (((by fun_prop : Continuous fun p : ℝ × Unit => -Real.exp (-(p.1 - 2))).mul
      ((continuous_esF b).comp continuous_fst)).aestronglyMeasurable) ?_
  filter_upwards [es_ae_pos] with p hp
  have hF := esF_nonneg hbA p.1
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg hF]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hF

/-- **`RouteI`**, from the integrable principal. -/
lemma esModel_routeI : esModel.auxR1RouteI (fun _ => (2 : ℝ)) 2 :=
  GeneralSignalModel.AuxR1Setup.lcu_routeI_of_principal esModel_principalIntegrableNear

/-- The utility is nondecreasing in the wage at every action of `A`. -/
lemma esModel_mono : ∀ b ∈ esModel.A, 2 < b → ∀ w, 0 ≤ deriv (fun w => esModel.H w b) w := by
  intro b hb _ w
  have hb0 : b ≠ 0 := by
    have : (1 : ℝ) < b := hb.1
    positivity
  show 0 ≤ deriv (fun w => clH w b) w
  rw [(clH_hasDerivAt_w hb0 w).deriv]
  positivity

/-- **The temptation ratio has a measurable majorant**: `2(1 + e^x)`. On `x > 0`,
`∂H/∂w(2, b) = e^{−2} + e^{−b} ≤ 2` and `f(x, b) ≤ e^{−x} + 1 = (1 + e^x)·f(x, 2)`. -/
lemma esModel_majorized : esModel.TemptationRatioMajorized (fun _ => (2 : ℝ)) 2 := by
  refine ⟨fun p => 2 * (1 + Real.exp p.1), by fun_prop, fun b hb _ => ?_⟩
  have hbA : b ∈ Ioo (1 : ℝ) 3 := hb
  have hb0 : b ≠ 0 := by
    have : (1 : ℝ) < b := hb.1
    positivity
  filter_upwards [es_ae_pos] with p hp
  show |deriv (fun w => clH w b) (2 : ℝ)| * esF b p.1 ≤ 2 * (1 + Real.exp p.1) * esF 2 p.1
  rw [(clH_hasDerivAt_w hb0 2).deriv, abs_of_pos (by positivity), esF_two]
  have e1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have e2 : Real.exp (b * (1 - 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hbA.1])
  have hF := esF_le hbA hp.le
  have hF0 := esF_nonneg hbA p.1
  have hexp : Real.exp p.1 * Real.exp (-p.1) = 1 := by
    rw [← Real.exp_add]
    simp
  calc (Real.exp (-2) + Real.exp (b * (1 - 2))) * esF b p.1
      ≤ 2 * (Real.exp (-p.1) + 1) := mul_le_mul (by linarith) hF hF0 (by norm_num)
    _ = 2 * (1 + Real.exp p.1) * Real.exp (-p.1) := by linear_combination (-2 : ℝ) * hexp

/-- The utility at the contract is bounded near `2`: for `b ∈ [3/2, 5/2]`,
`−1 ≤ clH(2, b) ≤ 2`. -/
lemma esModel_utilityBoundedNear : esModel.UtilityBoundedNear (fun _ => (2 : ℝ)) 2 := by
  refine ⟨1 / 2, by norm_num, 3, fun b hb => ae_of_all _ fun p => ?_⟩
  have hb1 : (3 : ℝ) / 2 ≤ b := by linarith [hb.1]
  have hbpos : 0 < b := by linarith
  show |clH 2 b| ≤ 3
  unfold clH
  have hu := Real.exp_pos (b * (1 - 2))
  have hu1 : Real.exp (b * (1 - 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he := Real.exp_pos (-2)
  have he1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hq0 : 0 ≤ (2 - Real.exp (b * (1 - 2))) / b := div_nonneg (by linarith) hbpos.le
  have hq2 : (2 - Real.exp (b * (1 - 2))) / b ≤ 2 := by
    rw [div_le_iff₀ hbpos]
    nlinarith
  have e : -Real.exp (-2) - (Real.exp (b * (1 - 2)) - 2) / b =
      -Real.exp (-2) + (2 - Real.exp (b * (1 - 2))) / b := by ring
  rw [e, abs_le]
  constructor <;> linarith

/-- **The example.** At `a = 2` and `s ≡ 2`: the payoff is not uniformly integrable near `2`,
yet `RouteE`, `RouteI`, `∂H/∂w ≥ 0` at the high actions and `TemptationRatioMajorized` hold,
together with the third witness of `RouteEIWitness`. -/
theorem esModel_routeFactsMajorantBranch :
    ¬ esModel.PayoffUINear 2 ∧ esModel.auxR1RouteE (fun _ => (2 : ℝ)) 2 ∧
      esModel.auxR1RouteI (fun _ => (2 : ℝ)) 2 ∧
      (∀ b ∈ esModel.A, 2 < b → ∀ w, 0 ≤ deriv (fun w => esModel.H w b) w) ∧
      esModel.TemptationRatioMajorized (fun _ => (2 : ℝ)) 2 ∧
      (esModel.UtilityBoundedNear (fun _ => (2 : ℝ)) 2 ∧
        esModel.PrincipalIntegrableNear (fun _ => (2 : ℝ)) 2) :=
  ⟨esModel_not_payoffUI, esModel_routeE, esModel_routeI, esModel_mono, esModel_majorized,
    esModel_utilityBoundedNear, esModel_principalIntegrableNear⟩

end HolmstromProofs.H79R1EscapeModel
