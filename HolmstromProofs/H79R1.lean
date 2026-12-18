/-
Holmström (1979), "Moral Hazard and Observability", *Remarks:* (1), p. 86 — item `H79-R1`
of the reference ledger (`ledger/paper-reference/Holmstrom1979.md` in `formal-economics`).

This file attacks the `sorry` of
`Papers.Holmstrom1979.GeneralSignalModel.valuable_of_informative` (in
`Papers/Holmstrom1979/NonseparableValueOfInformation.lean`). It does not edit the reference:
it states, under its own name, a theorem with **exactly the same hypotheses and conclusion**
(`valuable_of_informative_candidate`) and proves it, leaving the debt that remains on
named, top-level lemmas.

Structure (each piece is a separate declaration):

* `of_routeFacts`           — proved: R1 from the three facts `auxR1RouteE/F/I` (reference).
* `of_boundedPayoff_of_routeF` — proved, new: with bounded payoff, `RouteE` and `RouteI` come
  for free, so the only thing missing is `RouteF`.
* `of_boundedPayoff_of_compactUpperSlices` — proved: the reference's bounded regime.
* `isCompact_inter_Ici_of_isClosed_of_bddAbove`, `of_boundedPayoff_of_isClosed_of_bddAbove`
  — proved, new: a sufficient condition on `A` that is easy to check.
* `routeE_routeI_of_pay`     — proved, new: `RouteE` and `RouteI` from a bounded payoff, a
  local likelihood-ratio bound, or a bounded utility with an integrable principal
  (`H79R1Unbounded.lean`).
* `gap_farActions`           — `RouteE`, `RouteI`, `RouteF` false: proved by cases on the cliff
  (`H79R1Cliff.lean`); above `c`, by cases on a safe informative band (`H79R1Band.lean`), then
  on an unattractive pay ceiling (`H79R1HighAction.lean`) and on mass below the cliff
  (`H79R1BelowCliff.lean`), then on the integrated temptation (`H79R1Temptation.lean`), then on
  the cone (`H79R1ConeFar.lean`, `H79R1ConeC.lean`, `H79R1ConeCover.lean`,
  `H79R1ConeRZero.lean`), then on a stable temptation profile (`H79R1Stable.lean`), then on a
  temptation bounded by the utility slack (`H79R1Slack.lean`), then on a knife-edge stable
  profile (`H79R1Move.lean`, moving the action without Borch), then on ordered risk aversion
  with a flat stable profile (`H79R1Ordered.lean`), then on unattractive far distributions
  (`H79R1FarDist.lean`), with the debt left in `gap_farDistributionAttractive` (the cone filter
  does not cover, whatever the sign of `R`, every stable temptation profile is spanned by the
  three weights at `a` and knife-edge, the temptation outruns the slack, risk aversion is not
  ordered above `a` or no stable profile is flat, and the far outcome distributions stay
  attractive under the utility of every fixed action) — OPEN (`sorry`).
* `gap_noRouteFacts`         — `RouteE` or `RouteI` fails: proved by cases
  (`H79R1RouteFacts.lean`), with the debt left in `gap_routeIDegenerate` (`RouteI` fails, which
  forces `R = 0`, principal's utility `0` at `a` and non-integrability at actions accumulating at
  `a`) and `gap_noRouteE` (`RouteI` holds, `RouteE` fails) — OPEN (`sorry`). It replaces, since
  17/12, the former leaf `gap_noRouteWitness`.
* `valuable_of_informative_candidate` — the full statement, proved from the pieces above;
  its only debt is `gap_farDistributionAttractive`, `gap_routeIDegenerate` and `gap_noRouteE`.
* `valuable_of_informative_of_routeFacts` — alternative proposal (the reference's hypotheses
  plus `RouteE` and `RouteI` themselves); its only debt is `gap_farDistributionAttractive`.
* `valuable_of_informative_of_routeFacts_of_majorant` — alternative proposal (`RouteE`,
  `RouteI`, utility nondecreasing in the wage at the high actions and a measurable majorant of
  the temptation ratio), proved with no `sorry`.
* `valuable_of_informative_of_payoffUI` and `valuable_of_informative_of_payoffUI_of_majorant` —
  the same two with a payoff uniformly integrable near `a`, which gives both routes.

That `RouteF` does not follow from the hypotheses on `H` is shown in `H79R1RouteF.lean`.
-/
import Papers.Holmstrom1979.NonseparableValueOfInformation
import HolmstromProofs.H79R1Cliff
import HolmstromProofs.H79R1Band
import HolmstromProofs.H79R1HighAction
import HolmstromProofs.H79R1BelowCliff
import HolmstromProofs.H79R1Unbounded
import HolmstromProofs.H79R1Temptation
import HolmstromProofs.H79R1ConeFar
import HolmstromProofs.H79R1ConeC
import HolmstromProofs.H79R1ConeCover
import HolmstromProofs.H79R1ConeRZero
import HolmstromProofs.H79R1Stable
import HolmstromProofs.H79R1Slack
import HolmstromProofs.H79R1Move
import HolmstromProofs.H79R1Ordered
import HolmstromProofs.H79R1FarDist
import HolmstromProofs.H79R1RouteFacts

open MeasureTheory Set Filter Topology

namespace HolmstromProofs.H79R1

open Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y] (M : GeneralSignalModel Y)

/-! ### 1. Reductions already available in the reference -/

/-- R1 from the three facts `auxR1RouteE`, `auxR1RouteF`, `auxR1RouteI` (wrapper around
`GeneralSignalModel.aux_r1_dominates_of_routeFacts`). -/
theorem of_routeFacts (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRF : M.auxR1RouteF a) (hRI : M.auxR1RouteI s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  M.aux_r1_dominates_of_routeFacts hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
    hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRF hRI

/-- **New.** With a bounded payoff, the only missing route fact is `RouteF`: `RouteE` and
`RouteI` follow from `AuxR1Setup.routeE_of_bounded` and `AuxR1Setup.routeI_of_bounded`. This
generalizes `aux_r1_dominates_of_bounded`, which asked for compact upper slices of `A` only
to obtain `RouteF`. -/
theorem of_boundedPayoff_of_routeF (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hRF : M.auxR1RouteF a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  exact of_routeFacts M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1
    hH1d hsep hquad hquadlb hreg hzf hinf (H.routeE_of_bounded hX) hRF (H.routeI_of_bounded hX)

/-- The reference's bounded regime (`aux_r1_dominates_of_bounded`), obtained here from
`of_boundedPayoff_of_routeF` and `aux_r1_routeF_of_compact`. -/
theorem of_boundedPayoff_of_compactUpperSlices (hdens : M.Density)
    (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X)
    (hcpt : ∀ ρ > 0, IsCompact (M.A ∩ Ici (a + ρ))) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  of_boundedPayoff_of_routeF M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc
    hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hX (M.aux_r1_routeF_of_compact hconc hH2 hcpt)

/-! ### 2. A checkable sufficient condition on `A` (new) -/

/-- If `A` is closed and bounded above, every upper slice `A ∩ [t, ∞)` is compact. -/
lemma isCompact_inter_Ici_of_isClosed_of_bddAbove {A : Set ℝ} (hc : IsClosed A)
    (hb : BddAbove A) (t : ℝ) : IsCompact (A ∩ Ici t) := by
  obtain ⟨B, hB⟩ := hb
  refine (isCompact_Icc (a := t) (b := B)).of_isClosed_subset (hc.inter isClosed_Ici) ?_
  intro x hx
  exact ⟨hx.2, hB hx.1⟩

/-- **Alternative proposal (adds hypotheses, flagged):** R1 with a bounded payoff and `A`
closed and bounded above. The extra hypotheses `hX`, `hAc`, `hAb` are **not** in the
paper. -/
theorem of_boundedPayoff_of_isClosed_of_bddAbove (hdens : M.Density)
    (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hAc : IsClosed M.A) (hAb : BddAbove M.A) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  of_boundedPayoff_of_compactUpperSlices M hdens hderiv hFa h21 hGconc s a hsb hinterior hband
    hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hX
    (fun ρ _ => isCompact_inter_Ici_of_isClosed_of_bddAbove hAc hAb (a + ρ))

/-! ### 3. The remaining debt — named, top-level lemmas

The lemmas below carry **all** the hypotheses of R1 (the same as
`GeneralSignalModel.valuable_of_informative`) plus the case hypotheses. The far-action lemmas
also carry `RouteE` and `RouteI` themselves. Until 17/12 they also carried a witness
`hpay : RouteEIWitness` (bounded payoff, local likelihood-ratio bound, bounded utility or
uniformly integrable upper tail, with an integrable principal); no proved lemma used it, so it was
dropped and the open lemmas became more general. Since 18/12 `gap_farDistributionAttractive` has a
**numerical** counterexample (section 28.6 of `notas/H79R1-gap-farActions.md`: a two-outcome cliff
model on the knife edge, with a pay floor just below the cliff); it is not formalized. -/

/-- `RouteE` and `RouteI` from a bounded payoff (reference), from a local likelihood-ratio bound,
or from a bounded utility near `a` with an integrable principal (`H79R1Unbounded.lean`). -/
theorem routeE_routeI_of_pay (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hpay : M.RouteEIWitness s a) :
    M.auxR1RouteE s a ∧ M.auxR1RouteI s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  exact H.lcu_routeE_routeI hpay

/-- **OPEN — the far distributions are attractive.** Everything of `gap_knifeEdgeCore`, and
moreover the far outcome distributions are **not** unattractive at any fixed action
(`¬ FarDistributionUnattractive`, `hFD`): for every action `B ≥ a` and every `κ > 0` some action
`b ≥ B` has `∫ H(s, B)·f_b > EU_s(a) − κ` (or that integral is not integrable). With
`MarginalDisutilityPos` this is necessary for a far action to stay tempting under the
perturbation, beyond first order (section 26 of `notas/H79R1-gap-farActions.md`).

**Numerically false** (section 28.6 of the note, 18/12): in a two-outcome cliff model on the
knife edge, with a pay floor `c` just below the cliff and a rare cell `(0,0)`, no `(σ, a')`
beats the payoff-only contract. So this leaf, and R1 as formalized, need an extra hypothesis; the
proved corollaries (e.g. `valuable_of_informative_of_routeFacts_of_farDist`) are the correct
versions. -/
theorem gap_farDistributionAttractive
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hmaj : ¬ ((∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a))
    (hcov : ¬ M.ConeFilterCovers s a)
    (hSS : ∀ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q → M.StableProfileSpanned s a q)
    (hTS : ¬ M.TemptationSlackBounded s a)
    (hSK : ∀ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q → M.StableProfileKnife s a q)
    (hFL : ¬ (M.RiskAversionOrderedAbove a ∧
      ∃ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q ∧ M.StableProfileFlat s a q))
    (hFD : ¬ M.FarDistributionUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  sorry

/-- **Knife edge, core**, proved by cases (since 18/12): unattractive far distributions close it
(`lcd_dominates`, `H79R1FarDist.lean`); otherwise it rests on `gap_farDistributionAttractive`.
Here, besides everything of `gap_knifeEdge`, either the agent's risk aversion is **not** ordered
above `a` (`RiskAversionOrderedAbove`, Arrow–Pratt) or no stable profile is flat
(`StableProfileFlat`: `q/U'(s) = γ₁ f_a`), `hFL`. By section 24.8 of
`notas/H79R1-gap-farActions.md` the knife edge is, on paper, the KKT system of the problem with
`y` when an incentive constraint is active "at infinity". -/
theorem gap_knifeEdgeCore
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hmaj : ¬ ((∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a))
    (hcov : ¬ M.ConeFilterCovers s a)
    (hSS : ∀ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q → M.StableProfileSpanned s a q)
    (hTS : ¬ M.TemptationSlackBounded s a)
    (hSK : ∀ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q → M.StableProfileKnife s a q)
    (hFL : ¬ (M.RiskAversionOrderedAbove a ∧
      ∃ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q ∧ M.StableProfileFlat s a q)) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hFD : M.FarDistributionUnattractive s a
  · exact M.lcd_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hFD
  · exact gap_farDistributionAttractive M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior
      hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU
      hBC hIT hCD hFB hmaj hcov hSS hTS hSK hFL hFD

/-- **Knife edge**, proved by cases (since 18/12): with risk aversion ordered above `a` and a flat
stable profile it closes by moving the action (`lco_dominates_of_flat`, `H79R1Ordered.lean`);
otherwise it rests on `gap_knifeEdgeCore`. Here, besides everything of
`gap_temptationOutrunsSlack`, every stable temptation profile is knife-edge (`hSK`,
`StableProfileKnife`, `H79R1Move.lean`): global Borch, or the spanned profile
`q/U'(s) = γ₁ f_a + γ₂ (f_a' + κ f_a) + γ₃ mrs·f_a` has `γ₂` between `min (R·c) (R·B)·|γ₃|` and
`max (R·c) (R·B)·|γ₃|` (`R` the principal's marginal value of the action; `c, B > 0` from the
quadratic bounds of the agent's choice). Moving the action in either direction (section 24 of
`notas/H79R1-gap-farActions.md`) closes every other aligned profile without Borch. -/
theorem gap_knifeEdge
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hmaj : ¬ ((∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a))
    (hcov : ¬ M.ConeFilterCovers s a)
    (hSS : ∀ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q → M.StableProfileSpanned s a q)
    (hTS : ¬ M.TemptationSlackBounded s a)
    (hSK : ∀ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q → M.StableProfileKnife s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hFL : M.RiskAversionOrderedAbove a ∧
      ∃ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q ∧ M.StableProfileFlat s a q
  · obtain ⟨hord, q, hst, hflat⟩ := hFL
    exact M.lco_dominates_of_flat hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hord hst hflat
  · exact gap_knifeEdgeCore M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU hBC hIT hCD
      hFB hmaj hcov hSS hTS hSK hFL

/-- **The temptation outruns the slack**, proved by cases (since 18/12): a stable profile that is
spanned but not knife-edge closes it by moving the action (`lcm_dominates_of_notKnife`,
`H79R1Move.lean`); otherwise it rests on `gap_knifeEdge`. Here, besides everything of
`gap_stableSpanned`, the temptation is **not** bounded by the slack (`¬ TemptationSlackBounded`):
over some pay band, the integrated temptation `∫ |∂H/∂w (s, b)|·f_b` of the high actions is not
`O(EU_s(a) − EU_s(b))`. See `notas/H79R1-gap-farActions.md`, sections 21 to 24. -/
theorem gap_temptationOutrunsSlack
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hmaj : ¬ ((∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a))
    (hcov : ¬ M.ConeFilterCovers s a)
    (hSS : ∀ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q → M.StableProfileSpanned s a q)
    (hTS : ¬ M.TemptationSlackBounded s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hK : ∃ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q ∧ ¬ M.StableProfileKnife s a q
  · obtain ⟨q, hst, hnk⟩ := hK
    exact M.lcm_dominates_of_notKnife hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hst (hSS q hst) hnk
  · push Not at hK
    exact gap_knifeEdge M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc
      hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU hBC hIT hCD hFB hmaj
      hcov hSS hTS hK

/-- **Every stable temptation profile is spanned**, proved by cases (since 18/12): a temptation
bounded by the slack (`TemptationSlackBounded`) closes it through the reference's trichotomy
(`lct_dominates`, `H79R1Slack.lean`); otherwise it rests on `gap_temptationOutrunsSlack`. Here every
stable temptation profile `q` (`TemptationProfileStable`: on each pay band, along the high
actions, `∂H/∂w (s, b)·f_b = T(b)·q + r_b` with `T(b) ≥ 0` and `∫ |r_b| ≤ C₀·(EU_s(a) − EU_s(b))`)
has `q/U'(s)` almost everywhere in the span of `f_a`, `f_a' + κ f_a` and `mrs·f_a`
(`StableProfileSpanned`). See `notas/H79R1-gap-farActions.md`, sections 21, 22 and 23. -/
theorem gap_stableSpanned
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hmaj : ¬ ((∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a))
    (hcov : ¬ M.ConeFilterCovers s a)
    (hSS : ∀ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q → M.StableProfileSpanned s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hTS : M.TemptationSlackBounded s a
  · exact M.lct_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hTS
  · exact gap_temptationOutrunsSlack M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior
      hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU
      hBC hIT hCD hFB hmaj hcov hSS hTS

/-- **The cone filter does not cover**, proved by cases (since 17/12, 23h40): a stable temptation
profile that is not spanned closes it (`lcs_dominates_of_notSpanned`, `H79R1Stable.lean`: signed
tangent, four-functional alternative, global Borch through case C); otherwise it rests on
`gap_stableSpanned`. The context: no sequence of measurable sets with bounded cone temptation has
a `ν`-null intersection (`¬ ConeFilterCovers`), **whatever the sign of `R`**
(`false_of_coneFilterCovers_all`), and the sufficient condition of `false_of_majorant_all` fails
(`hmaj`). See `notas/H79R1-gap-farActions.md`, sections 16.10, 16.12, 16.13, 16.15, 20 and 21. -/
theorem gap_noConeCover
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hmaj : ¬ ((∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a))
    (hcov : ¬ M.ConeFilterCovers s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hS : ∃ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q ∧ ¬ M.StableProfileSpanned s a q
  · obtain ⟨q, hq, hsp⟩ := hS
    exact M.lcs_dominates_of_notSpanned hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hq hsp
  · push Not at hS
    exact gap_stableSpanned M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU hBC hIT
      hCD hFB hmaj hcov hS

/-- **No usable cone, no first-best sharing off a usable set**, proved by cases. An enumerable
cover by sets with bounded cone temptation is contradictory whatever the sign of `R`
(`false_of_coneFilterCovers_all`, `H79R1ConeRZero.lean`): with `R ≠ 0`, `noCone_score` makes the
score at `a` a function of `x` alone off each set, and the gluing gives `Eq16At a` against `no16`;
with `R = 0`, each set gives the score case or first-best sharing off it, and along the cover one
of the two holds in the whole tail, which gives `Eq16At a` or global Borch, and then `R > 0` by
`R_pos`. Such a cover exists when the utility is nondecreasing in the wage at the high actions and
the temptation ratio has a measurable majorant (`false_of_majorant_all`). Without that condition
and without a cover it rests on `gap_noConeCover`. See `notas/H79R1-gap-farActions.md`,
sections 16.5, 16.8, 16.10, 16.12, 16.13 and 16.15. -/
theorem gap_noConeFirstBest
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf,
    hDA, hAD, hDc⟩
  by_cases hmaj : (∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a
  · exact (H.false_of_majorant_all hCD hFB hmaj.1 hmaj.2).elim
  by_cases hcov : M.ConeFilterCovers s a
  · exact (H.false_of_coneFilterCovers_all hCD hFB hcov).elim
  · exact gap_noConeCover M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU hBC hIT
      hCD hFB hmaj hcov

/-- **No usable cone**, proved by cases: with first-best sharing off a usable `Z` it is closed by
`lcz_dominates_firstBest` (`H79R1ConeC.lean`); otherwise it rests on `gap_noConeFirstBest`. Here
`ConeDirectionAvailable` fails: for every measurable `Z` with bounded cone temptation and with
`f_a' + κ f_a` not a.e. zero off `Z`, the Farkas certificate `ConeCertificate` holds — a
one-sided version of the first-order condition (16) of the paper. See
`notas/H79R1-gap-farActions.md`, sections 16.3–16.5. -/
theorem gap_noConeDirection
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hFB : M.ConeFirstBestAvailable s a
  · exact M.lcz_dominates_firstBest hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hFB
  · exact gap_noConeFirstBest M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband
      hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU hBC
      hIT hCD hFB

/-- **Far actions, unbounded integrated temptation**, proved by cases: with a usable cone it is
closed by `lcz_dominates` (`H79R1ConeFar.lean`); otherwise it rests on `gap_noConeDirection`.
Here `IntegratedTemptationBounded` fails: along the high actions, `E_b[|∂H/∂w (s, b)|]` over the
states paid in some band `[c + γ, m]` is unbounded. See `notas/H79R1-gap-farActions.md`,
sections 15–16. -/
theorem gap_temptationUnbounded
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hCD : M.ConeDirectionAvailable s a
  · exact M.lcz_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hCD
  · exact gap_noConeDirection M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband
      hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU hBC
      hIT hCD

/-- **Far actions, pay touching the cliff**, proved by cases: with a bounded integrated
temptation it is closed by `lci_dominates` (`H79R1Temptation.lean`); otherwise it rests on
`gap_temptationUnbounded`. Here `RouteE` and `RouteI` hold, `RouteF` fails, the cliff is above
`c`, there is no safe informative band, every high action stays attractive at the pay ceiling of
`s`, and `BelowCliffMass` fails. See `notas/H79R1-gap-farActions.md`, sections 13–15. -/
theorem gap_payTouchesCliff
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hIT : M.IntegratedTemptationBounded s a
  · exact M.lci_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hIT
  · exact gap_temptationUnbounded M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband
      hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU hBC
      hIT

/-- **Far actions, attractive high actions**, proved by cases: with mass below the cliff it is
closed by `lcm_dominates` (`H79R1BelowCliff.lean`); otherwise it rests on
`gap_payTouchesCliff`. The example of `H79R1RouteF.lean` is **not** in this case
(`exH_highActionUnattractive`). See `notas/H79R1-gap-farActions.md`, sections 10–13. -/
theorem gap_highActionsAttractive
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hBC : M.BelowCliffMass s a
  · exact M.lcm_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hBC
  · exact gap_payTouchesCliff M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU hBC

/-- **Far actions, no safe informative band**, proved by cases: with an unattractive pay ceiling
it is closed by `lch_dominates` (`H79R1HighAction.lean`); otherwise it rests on
`gap_highActionsAttractive`. -/
theorem gap_noSafeBand
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hHU : M.PayCeilingUnattractive s a
  · exact M.lch_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hHU
  · exact gap_highActionsAttractive M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB hHU

/-- **Far actions, cliff above the minimum pay**, proved by cases: with a safe informative band
it is closed by `lc_dominates_of_safeBand` (`H79R1Band.lean`); without one it rests on
`gap_noSafeBand`. -/
theorem gap_cliffAboveMinPay
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hSB : M.SafeInformativeBand s a
  · exact M.lc_dominates_of_safeBand hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hSB
  · exact gap_noSafeBand M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl hSB

/-- **Far actions** (`RouteE` and `RouteI` hold, `RouteF` false), proved by cases on the
position of the cliff: at or below the minimum pay `c` it is closed by
`lc_dominates_of_routeFAbove` (`H79R1Cliff.lean`); above `c` it rests on
`gap_cliffAboveMinPay`. -/
theorem gap_farActions
    (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hcl : CliffAtOrBelowMinPay M a
  · exact M.lc_dominates_of_routeFAbove hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE
      (routeFAbove_of_cliff M hconc hH2 hA (interior_subset hinterior) hcl) hRI
  · exact gap_cliffAboveMinPay M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF hcl

/-- **OPEN — `RouteI` fails (degenerate case).** By `not_routeI_iff` (`H79R1RouteFacts.lean`),
the principal's marginal return `R` is `0`, the principal's expected utility at `a` is `0`, and
the principal's utility `G(x − s)·f_b` is not integrable at actions `b ≠ a` arbitrarily close to
`a`. The Bochner integral of a non-integrable function is the junk value `0` in Mathlib, and these
junk values are compatible with the derivative that `DiffUnderIntegralAt` gives at `a` only in
this case. See `notas/H79R1-gap-farActions.md`, section 17. -/
theorem gap_routeIDegenerate (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν = 0)
    (hP0 : M.principalEU (payoffOnly s) a = 0)
    (hni : ∀ r > 0, ∃ b ∈ M.A, 0 < |b - a| ∧ |b - a| < r ∧
      ¬ Integrable (fun p => M.G (p.1 - s p.1) * M.f p.1 p.2 b) M.ν) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  sorry

/-- **OPEN — `RouteI` holds, `RouteE` fails.** The agent's expected utility at the contract is
not upper semicontinuous at some actions `b ≠ a` arbitrarily close to `a`. Its integrand
`H(s(x), b)·f_b` **is** integrable at every `b ≠ a` close enough to `a`
(`agentIntegrable_near_of_quad`, from the two quadratic bounds), so what fails is the upper
semicontinuity of a genuine integral: mass escaping to the upper tail of `H(s(x), b)·f_b`. `RouteE`
is what gives the agent an exact best response to a perturbed contract near `a`. The four
witnesses of `RouteEIWitness` (`H79R1Unbounded.lean`) give it. See
`notas/H79R1-gap-farActions.md`, section 17. -/
theorem gap_noRouteE (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRI : M.auxR1RouteI s a) (hRE : ¬ M.auxR1RouteE s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  sorry

/-- **The route facts fail** (`¬ (RouteE ∧ RouteI)`), proved by cases: if `RouteI` fails it rests
on `gap_routeIDegenerate` (read through `not_routeI_iff`); otherwise `RouteE` fails and it rests
on `gap_noRouteE`. This replaces, since 17/12, the former leaf `gap_noRouteWitness` (no witness
for the two routes), which also contained models where both routes hold. -/
theorem gap_noRouteFacts (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f)
    (hRR : ¬ (M.auxR1RouteE s a ∧ M.auxR1RouteI s a)) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hRI : M.auxR1RouteI s a
  · exact gap_noRouteE M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc
      hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRI (fun hRE => hRR ⟨hRE, hRI⟩)
  · obtain ⟨hR0, hP0, hni⟩ := GeneralSignalModel.not_routeI_iff.1 hRI
    exact gap_routeIDegenerate M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG
      hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hR0 hP0 hni

/-! ### 4. The full statement -/

/-- **`H79-R1`, candidate.** Same hypotheses and conclusion as
`Papers.Holmstrom1979.GeneralSignalModel.valuable_of_informative`. Proved by cases on the route
facts themselves: if `RouteE` and `RouteI` hold (for instance under any `RouteEIWitness`), `RouteF`
closes it (`of_routeFacts`), and otherwise it rests on `gap_farActions`. If one of the two routes
fails it rests on `gap_noRouteFacts`. -/
theorem valuable_of_informative_candidate (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hRR : M.auxR1RouteE s a ∧ M.auxR1RouteI s a
  · obtain ⟨hRE, hRI⟩ := hRR
    by_cases hRF : M.auxR1RouteF a
    · exact of_routeFacts M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRF hRI
    · exact gap_farActions M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF
  · exact gap_noRouteFacts M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior
      hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRR

/-- **`H79-R1` with the route facts** (alternative proposal, extra hypotheses `RouteE` and
`RouteI`). Besides the reference's hypotheses it assumes the two local route facts themselves:
`hRE` (the agent's expected utility at the contract is upper semicontinuous at the actions near
`a`) and `hRI` (the principal's utility is integrable near `a` in the degenerate case `R = 0`,
`principalEU(s, a) = 0`). It is weaker than asking `PayoffUINear a`, or any of the four witnesses
of `RouteEIWitness`, which all give both routes. The two leaves of `gap_noRouteFacts` do not
occur, so the only debt left is `gap_farDistributionAttractive`, through `gap_farActions`. -/
theorem valuable_of_informative_of_routeFacts (hdens : M.Density)
    (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hRF : M.auxR1RouteF a
  · exact of_routeFacts M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRF hRI
  · exact gap_farActions M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hRF

/-- **`H79-R1` with the route facts and the majorant condition** (alternative proposal, extra
hypotheses; no `sorry`). Besides the reference's hypotheses (minus `hunique`, which no step of this
branch uses) it assumes:

* `hRE`, `hRI`: the two local route facts `RouteE` and `RouteI`;
* `hmono`: the agent's utility is nondecreasing in the wage at every action above `a`;
* `hM : TemptationRatioMajorized s a`: the ratio `|∂H/∂w(s, b)|·f_b / f_a` has a measurable
  majorant for the actions above `a`.

The proof replays the case analysis of `gap_farActions` … `gap_noConeFirstBest`, closing each case
with the lemma that closes it there; at the leaf, `false_of_majorant_all` replaces
`gap_noConeCover`. -/
theorem valuable_of_informative_of_routeFacts_of_majorant (hdens : M.Density)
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
    (hmono : ∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w)
    (hM : M.TemptationRatioMajorized s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  by_cases hRF : M.auxR1RouteF a
  · exact of_routeFacts M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRF hRI
  by_cases hcl : CliffAtOrBelowMinPay M a
  · exact M.lc_dominates_of_routeFAbove hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG
      hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE
      (routeFAbove_of_cliff M hconc hH2 hA (interior_subset hinterior) hcl) hRI
  by_cases hSB : M.SafeInformativeBand s a
  · exact M.lc_dominates_of_safeBand hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hSB
  by_cases hHU : M.PayCeilingUnattractive s a
  · exact M.lch_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hHU
  by_cases hBC : M.BelowCliffMass s a
  · exact M.lcm_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hBC
  by_cases hIT : M.IntegratedTemptationBounded s a
  · exact M.lci_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hIT
  by_cases hCD : M.ConeDirectionAvailable s a
  · exact M.lcz_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hCD
  by_cases hFB : M.ConeFirstBestAvailable s a
  · exact M.lcz_dominates_firstBest hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hFB
  exact (H.false_of_majorant_all hCD hFB hmono hM).elim

/-- **`H79-R1` with the route facts and a stable temptation profile that is not spanned**
(alternative proposal, extra hypotheses; no `sorry`). Besides the reference's hypotheses (minus
`hunique`) it assumes `RouteE`, `RouteI` and a profile `q` with `TemptationProfileStable s a q`
(the marginal temptation of the high actions is, over each pay band, `T(b)·q` up to a remainder of
bounded integral) and `¬ StableProfileSpanned s a q` (`q/U'(s)` is not a combination of `f_a`,
`f_a' + κ f_a` and `mrs·f_a`). It is `lcs_dominates_of_notSpanned` (`H79R1Stable.lean`); no case
of `gap_farActions` is needed. -/
theorem valuable_of_informative_of_routeFacts_of_stableProfile (hdens : M.Density)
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
    (hq : ∃ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q ∧ ¬ M.StableProfileSpanned s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨q, hst, hsp⟩ := hq
  exact M.lcs_dominates_of_notSpanned hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
    hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hst hsp

/-- **`H79-R1` with the route facts and a temptation bounded by the slack** (alternative proposal,
extra hypotheses; no `sorry`). Besides the reference's hypotheses (minus `hunique`) it assumes
`RouteE`, `RouteI` and `TemptationSlackBounded s a`: over each pay band, the integrated temptation
`∫ |∂H/∂w (s, b)|·f_b` of the high actions is at most `L` times their utility slack
`EU_s(a) − EU_s(b)`. It is implied by `IntegratedTemptationBounded`
(`temptationSlackBounded_of_integrated`), so it generalizes the closure of `lci_dominates`. It is
`lct_dominates` (`H79R1Slack.lean`). -/
theorem valuable_of_informative_of_routeFacts_of_slack (hdens : M.Density)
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
    (hTS : M.TemptationSlackBounded s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  M.lct_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d
    hsep hquad hquadlb hreg hzf hinf hRE hRI hTS

/-- **`H79-R1` with the route facts and a stable temptation profile that is not knife-edge**
(alternative proposal, extra hypotheses; no `sorry`). Besides the reference's hypotheses (minus
`hunique`) it assumes `RouteE`, `RouteI` and a profile `q` with `TemptationProfileStable s a q` and
`¬ StableProfileKnife s a q`: no global Borch, and `q/U'(s)` either not spanned by `f_a`,
`f_a' + κ f_a`, `mrs·f_a` (`lcs_dominates_of_notSpanned`) or spanned with a coefficient of
`f_a' + κ f_a` outside the knife-edge band, so that moving the action up or down dominates
(`lcm_dominates_of_notKnife`, `H79R1Move.lean`). It contains
`valuable_of_informative_of_routeFacts_of_stableProfile`. -/
theorem valuable_of_informative_of_routeFacts_of_notKnife (hdens : M.Density)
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
    (hq : ∃ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q ∧ ¬ M.StableProfileKnife s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨q, hst, hnk⟩ := hq
  by_cases hsp : M.StableProfileSpanned s a q
  · exact M.lcm_dominates_of_notKnife hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hst hsp hnk
  · exact M.lcs_dominates_of_notSpanned hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hst hsp

/-- **`H79-R1` with the route facts, ordered risk aversion and a flat stable profile**
(alternative proposal, extra hypotheses; no `sorry`). Besides the reference's hypotheses (minus
`hunique`) it assumes `RouteE`, `RouteI`, `RiskAversionOrderedAbove a` (the agent is at least as
risk averse at the actions above `a` as at `a`, in the sense of Arrow–Pratt; it holds for
separable utility, `riskAversionOrderedAbove_of_separable`) and a stable profile `q` with
`q/U'(s) = γ₁ f_a` a.e. It is `lco_dominates_of_flat` (`H79R1Ordered.lean`). -/
theorem valuable_of_informative_of_routeFacts_of_orderedFlat (hdens : M.Density)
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
    (hord : M.RiskAversionOrderedAbove a)
    (hq : ∃ q : ℝ × Y → ℝ, M.TemptationProfileStable s a q ∧ M.StableProfileFlat s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨q, hst, hflat⟩ := hq
  exact M.lco_dominates_of_flat hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc
    hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hord hst hflat

/-- **`H79-R1` with the route facts and unattractive far distributions** (alternative proposal,
extra hypotheses; no `sorry`). Besides the reference's hypotheses (minus `hunique`) it assumes
`RouteE`, `RouteI` and `FarDistributionUnattractive`: some action `B ≥ a` and `κ > 0` have
`∫ H(s, B)·f_b ≤ EU_s(a) − κ` at every action `b ≥ B`. No bound on the payoff, on `s` or on the
temptation. It is `lcd_dominates` (`H79R1FarDist.lean`). -/
theorem valuable_of_informative_of_routeFacts_of_farDist (hdens : M.Density)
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
    (hFD : M.FarDistributionUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  M.lcd_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d
    hsep hquad hquadlb hreg hzf hinf hRE hRI hFD

/-- **`H79-R1`, corrected — the official version of this project** (alternative proposal, two
extra hypotheses, flagged; no `sorry`). It keeps the reference's hypotheses (minus `hunique`,
which this branch does not use) and adds:

* `hpay : RouteEIWitness s a`: a bounded payoff (the reference's own regime), or a local
  likelihood-ratio bound, or a bounded utility near `a`, or a uniformly integrable upper tail of
  the agent's utility, the last two with an integrable principal. It gives `RouteE` and `RouteI`
  (`routeE_routeI_of_pay`);
* `hFD : FarDistributionUnattractive s a`: some action `B ≥ a` and some `κ > 0` have
  `∫ H(s, B)·f_b ≤ EU_s(a) − κ` at every action `b ≥ B` (the outcome distributions of the far
  actions, valued with the utility of one fixed action, are worse than the agent's utility at `a`).

**Why an extra hypothesis is needed.** As formalized, R1 fails, non-generically (section 28.6 of
`notas/H79R1-gap-farActions.md`, numerical, not formalized). In a two-outcome model with a
"cliff" in the agent's utility, a pay floor just below the cliff and the incentive constraint "at
infinity" active, the signal is informative and worthless. There `FarDistributionUnattractive`
fails: it is the hypothesis that excludes the counterexample. -/
theorem valuable_of_informative_corrected (hdens : M.Density) (hderiv : M.DerivsWellDefined)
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
    (hpay : M.RouteEIWitness s a) (hFD : M.FarDistributionUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨hRE, hRI⟩ := routeE_routeI_of_pay M hdens hderiv hFa h21 hGconc s a hsb hinterior hband
    hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay
  exact valuable_of_informative_of_routeFacts_of_farDist M hdens hderiv hFa h21 hGconc s a hsb
    hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hFD

/-- **`H79-R1`, corrected, with a bounded payoff** (the reference's regime): the case of
`valuable_of_informative_corrected` whose route witness is `|x| ≤ X` a.e. The only extra hypothesis
left is `FarDistributionUnattractive s a`. -/
theorem valuable_of_informative_corrected_of_boundedPayoff (hdens : M.Density)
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
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) (hFD : M.FarDistributionUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a :=
  valuable_of_informative_corrected M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA
    hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf (Or.inl hX) hFD

/-- **`H79-R1` with a uniformly integrable payoff near `a`** (extra hypothesis, a weakening of the
reference's bounded payoff). `PayoffUINear a` is a route witness (`routeEIWitness_of_payoffUI`),
so both routes hold and this is a case of `valuable_of_informative_of_routeFacts`: the only debt
left is `gap_farDistributionAttractive`. -/
theorem valuable_of_informative_of_payoffUI (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f)
    (hUI : M.PayoffUINear a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  have hpay : M.RouteEIWitness s a := H.routeEIWitness_of_payoffUI hUI
  obtain ⟨hRE, hRI⟩ := routeE_routeI_of_pay M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay
  exact valuable_of_informative_of_routeFacts M hdens hderiv hFa h21 hGconc s a hsb hunique
    hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI

/-- **`H79-R1` with a uniformly integrable payoff and the majorant condition** (alternative
proposal, extra hypotheses; no `sorry`). Besides the reference's hypotheses (minus `hunique`,
which no step of this branch uses) it assumes:

* `hUI : PayoffUINear a`: the payoff is uniformly integrable near `a`;
* `hmono`: the agent's utility is nondecreasing in the wage at every action above `a`;
* `hM : TemptationRatioMajorized s a`: the ratio `|∂H/∂w(s, b)|·f_b / f_a` has a measurable
  majorant for the actions above `a`.

Until 17/12 it also asked `R ≠ 0`; the subcase `R = 0` is now closed by
`false_of_coneFilterCovers_of_RZero` (`H79R1ConeRZero.lean`). `PayoffUINear a` gives both routes
(`routeEIWitness_of_payoffUI`), so this is a case of
`valuable_of_informative_of_routeFacts_of_majorant`. -/
theorem valuable_of_informative_of_payoffUI_of_majorant (hdens : M.Density)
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
    (hUI : M.PayoffUINear a)
    (hmono : ∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w)
    (hM : M.TemptationRatioMajorized s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA,
    hAD, hDc⟩
  have hpay : M.RouteEIWitness s a := H.routeEIWitness_of_payoffUI hUI
  obtain ⟨hRE, hRI⟩ := routeE_routeI_of_pay M hdens hderiv hFa h21 hGconc s a hsb hinterior
    hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay
  exact valuable_of_informative_of_routeFacts_of_majorant M hdens hderiv hFa h21 hGconc s a hsb
    hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hmono hM

end HolmstromProofs.H79R1
