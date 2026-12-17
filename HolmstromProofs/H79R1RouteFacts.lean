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
-/
import Papers.Holmstrom1979.NonseparableValueOfInformation

open MeasureTheory Set Filter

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

end GeneralSignalModel

end Papers.Holmstrom1979
