/-
`H79-R1` — what the failure of the route facts `RouteE` and `RouteI` means.

Mathematical notes: `notas/H79R1-gap-farActions.md`, section 17.

The Bochner integral of a non-integrable function is `0` in Mathlib, so `agentEU` and
`principalEU` take the junk value `0` where the integrand is not integrable. Two readings:

* **The agent's utility is integrable near `a`, for free** (`agentIntegrable_near_of_quad`). The
  two quadratic bounds of the reference sandwich `agentEU(b)` between `agentEU(a) − K(b − a)²` and
  `agentEU(a) − k(b − a)²`. At a non-integrable `b` the value is `0`, which forces
  `k(b − a)² ≤ agentEU(a) ≤ K(b − a)²`; that fails for every `b ≠ a` close enough to `a`. So a
  failure of `RouteE` (upper semicontinuity of `agentEU` at the actions near `a`) is a failure of
  upper semicontinuity of a genuine integral, not of integrability.
* **`RouteI` fails only in a degenerate case** (`not_routeI_iff`): `RouteI` is an implication
  whose premise is `R = 0` and `principalEU(s, a) = 0`, so its failure means exactly these two
  equalities together with a principal's utility that is not integrable at actions accumulating
  at `a`.
* **`RouteI` is `PrincipalIntegrableNear`** (`routeI_iff_principalIntegrableNear`) under
  `DiffUnderIntegralAt` and the feasibility of `(s, a)`: the derivative of the principal's
  expected utility at `a` rules out junk zeros near `a` outside the degenerate case.
-/
import HolmstromProofs.H79R1Unbounded

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y] {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ}

/-- **The agent's utility is integrable near `a`.** Under the two quadratic bounds of the
reference, `H(s(x), b)·f(x, y, b)` is `ν`-integrable at every action `b ≠ a` close enough to `a`:
otherwise its integral would be the junk value `0`, and the bounds would give
`k(b − a)² ≤ agentEU(a) ≤ K(b − a)²`. -/
lemma agentIntegrable_near_of_quad (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a) :
    ∃ r > 0, ∀ b ∈ M.A, 0 < |b - a| → |b - a| < r →
      Integrable (fun p => M.H (s p.1) b * M.f p.1 p.2 b) M.ν := by
  obtain ⟨k, hk, r₁, hr₁, hq⟩ := hquad
  obtain ⟨K, hK, r₂, hr₂, hql⟩ := hquadlb
  set E := M.agentEU (payoffOnly s) a with hE
  have key : ∀ b ∈ M.A, |b - a| ≤ r₁ → |b - a| ≤ r₂ →
      ¬ Integrable (fun p => M.H (s p.1) b * M.f p.1 p.2 b) M.ν →
      k * (b - a) ^ 2 ≤ E ∧ E ≤ K * (b - a) ^ 2 := by
    intro b hb h1 h2 hni
    have h0 : M.agentEU (payoffOnly s) b = 0 := integral_undef hni
    have e1 := hq b hb h1
    have e2 := hql b hb h2
    constructor <;> linarith
  by_cases hEpos : 0 < E
  · refine ⟨min (min r₁ r₂) (Real.sqrt (E / K)),
      lt_min (lt_min hr₁ hr₂) (Real.sqrt_pos.2 (div_pos hEpos hK)), ?_⟩
    intro b hb _ hbr
    by_contra hni
    have hb1 : |b - a| < min r₁ r₂ := lt_of_lt_of_le hbr (min_le_left _ _)
    have hbs : |b - a| < Real.sqrt (E / K) := lt_of_lt_of_le hbr (min_le_right _ _)
    obtain ⟨-, h2⟩ := key b hb (lt_of_lt_of_le hb1 (min_le_left _ _)).le
      (lt_of_lt_of_le hb1 (min_le_right _ _)).le hni
    have hsq : |b - a| ^ 2 < E / K := (Real.lt_sqrt (abs_nonneg _)).1 hbs
    rw [sq_abs, lt_div_iff₀ hK] at hsq
    linarith
  · refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
    intro b hb hb0 hbr
    by_contra hni
    obtain ⟨h1, -⟩ := key b hb (lt_of_lt_of_le hbr (min_le_left _ _)).le
      (lt_of_lt_of_le hbr (min_le_right _ _)).le hni
    have hpos : 0 < (b - a) ^ 2 := by
      rw [← sq_abs]
      exact pow_pos hb0 2
    have := mul_pos hk hpos
    linarith

/-- **Reading of `¬ RouteI`.** `RouteI` fails exactly when the principal's marginal return
`R = ∫ G(x − s)·f_a` is `0`, the principal's expected utility at `a` is `0`, and the principal's
utility `G(x − s)·f_b` is not integrable at actions `b ≠ a` arbitrarily close to `a`. -/
lemma not_routeI_iff :
    ¬ auxR1RouteI M s a ↔
      (∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν = 0 ∧
        M.principalEU (payoffOnly s) a = 0 ∧
        ∀ r > 0, ∃ b ∈ M.A, 0 < |b - a| ∧ |b - a| < r ∧
          ¬ Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν) := by
  unfold auxR1RouteI
  constructor
  · intro h
    refine ⟨?_, ?_, fun r hr => ?_⟩
    · by_contra hR
      exact h fun h' => absurd h' hR
    · by_contra hP
      exact h fun _ h' => absurd h' hP
    · by_contra hne
      apply h
      intro _ _
      refine ⟨r, hr, fun b hb h0 hbr => ?_⟩
      by_contra hni
      exact hne ⟨b, hb, h0, hbr, hni⟩
  · rintro ⟨hR, hP, hb⟩ h
    obtain ⟨r, hr, hint⟩ := h hR hP
    obtain ⟨b, hbA, h0, hbr, hni⟩ := hb r hr
    exact hni (hint b hbA h0 hbr)

/-- **`RouteI` gives an integrable principal near `a`**, under the reference's derivative
hypothesis and the feasibility of `(s, a)`. `DiffUnderIntegralAt` makes the principal's expected
utility `P` differentiable within `A` at `a`, with derivative `R`. If `P(a) ≠ 0`, continuity gives
`P(b) ≠ 0` near `a`; if `P(a) = 0` and `R ≠ 0`, the slope gives `P(b) ≠ 0` for `b ≠ a` near `a`.
Either way the integrand is integrable there, since a non-integrable one has integral `0`. In the
remaining case `R = 0`, `P(a) = 0`, it is `RouteI` itself. At `a`, it is feasibility. -/
lemma principalIntegrableNear_of_routeI (hsb : M.IsSecondBest s a)
    (hreg : M.DiffUnderIntegralAt s a) (hRI : auxR1RouteI M s a) :
    M.PrincipalIntegrableNear s a := by
  set R := ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν with hRdef
  set P : ℝ → ℝ := fun b => M.principalEU (payoffOnly s) b with hPdef
  have hD : HasDerivWithinAt P R M.A a := hreg.2.2.2.2.2.2
  have hia : Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 a) M.ν := hsb.1.2.1
  have key : ∀ b, P b ≠ 0 → Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν := by
    intro b hPb
    by_contra hni
    exact hPb (integral_undef hni)
  -- integrability at every `b ≠ a` of `A` close to `a`
  have hnear : ∃ r > 0, ∀ b ∈ M.A, 0 < |b - a| → |b - a| < r →
      Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν := by
    by_cases hdeg : R = 0 ∧ P a = 0
    · exact hRI hdeg.1 hdeg.2
    have hev : ∀ᶠ b in 𝓝[M.A \ {a}] a, P b ≠ 0 := by
      by_cases hPa : P a = 0
      · have hR : R ≠ 0 := fun h => hdeg ⟨h, hPa⟩
        have hsl := (hasDerivWithinAt_iff_tendsto_slope.1 hD).eventually_ne hR
        filter_upwards [hsl] with b hb hPb
        apply hb
        rw [slope_def_field, hPb, hPa, sub_zero, zero_div]
      · exact nhdsWithin_mono _ sdiff_subset (hD.continuousWithinAt.eventually_ne hPa)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    refine ⟨ε, hε, fun b hb h0 hbr => key b ?_⟩
    refine hball (by rwa [Real.dist_eq]) ⟨hb, fun hba => ?_⟩
    rw [Set.mem_singleton_iff.1 hba, sub_self, abs_zero] at h0
    exact lt_irrefl _ h0
  obtain ⟨r, hr, hint⟩ := hnear
  refine ⟨r, hr, fun b hb hbr => ?_⟩
  rcases eq_or_ne b a with rfl | hba
  · exact hia
  · exact hint b hb (abs_pos.2 (sub_ne_zero.2 hba)) hbr

/-- **`RouteI` is `PrincipalIntegrableNear`** under the reference's derivative hypothesis and the
feasibility of `(s, a)`. So the fourth witness of `RouteEIWitness` costs, beyond `RouteI`, only the
uniformly integrable upper tail of the agent's utility. -/
lemma routeI_iff_principalIntegrableNear (hsb : M.IsSecondBest s a)
    (hreg : M.DiffUnderIntegralAt s a) :
    auxR1RouteI M s a ↔ M.PrincipalIntegrableNear s a :=
  ⟨principalIntegrableNear_of_routeI hsb hreg, AuxR1Setup.lcu_routeI_of_principal⟩

end GeneralSignalModel

end Papers.Holmstrom1979
