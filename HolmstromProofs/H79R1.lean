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
  the cone (`H79R1ConeFar.lean`, `H79R1ConeC.lean`, `H79R1ConeCover.lean`), with the debt left
  in `gap_coneRZero` (`R = 0`) and `gap_noConeCover` (the cone filter does not cover) — OPEN
  (`sorry`).
* `gap_noRouteWitness`       — OPEN (`sorry`): none of the four witnesses for `RouteE` and
  `RouteI` holds.
* `valuable_of_informative_candidate` — the full statement, proved from the pieces above;
  its only debt is `gap_coneRZero`, `gap_noConeCover` and `gap_noRouteWitness`.
* `valuable_of_informative_of_payoffUI_of_majorant` — alternative proposal (payoff uniformly
  integrable near `a`, `R ≠ 0`, utility nondecreasing in the wage at the high actions and a
  measurable majorant of the temptation ratio), proved with no `sorry`.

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
also carry `RouteE` and `RouteI`, which hold under any `RouteEIWitness` (bounded payoff, local
likelihood-ratio bound, or bounded utility with an integrable principal); `hpay` records it. Neither open lemma
is known to be false. -/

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

/-- **OPEN — `R = 0` (frozen).** Everything of `gap_noConeFirstBest`, and moreover the
principal's marginal return `R = ∫ G(x − s)·f_a` is `0`. The reference excludes it only under
global Borch (`R_pos`, Proposition 1); here `mrs = α` holds only off the temptation core. See
`notas/H79R1-gap-farActions.md`, section 16.8. -/
theorem gap_coneRZero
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
    (hpay : M.RouteEIWitness s a)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν = 0) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  sorry

/-- **OPEN — the cone filter does not cover.** Everything of `gap_noConeFirstBest`, with
`R ≠ 0`, and moreover no sequence of measurable sets with bounded cone temptation has a
`ν`-null intersection (`¬ ConeFilterCovers`). A cover would close the case
(`false_of_coneFilterCovers`), so what is left is a condition on temptation alone: a set of
positive measure each of whose positive-measure subsets has unbounded cone temptation. The
sufficient condition of `false_of_majorant` (a utility nondecreasing in the wage at the high
actions and a measurable majorant of the temptation ratio, `TemptationRatioMajorized`) also
fails here (`hmaj`). See `notas/H79R1-gap-farActions.md`, sections 16.10, 16.12 and 16.13. -/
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
    (hpay : M.RouteEIWitness s a)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a)
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
    (hmaj : ¬ ((∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a))
    (hcov : ¬ M.ConeFilterCovers s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  sorry

/-- **No usable cone, no first-best sharing off a usable set**, proved by cases. With `R = 0` it
rests on `gap_coneRZero`. With `R ≠ 0`, `noCone_score` makes the score at `a` a function of `x`
alone off every measurable `Z` with bounded cone temptation; an enumerable cover by such sets
then gives `Eq16At a`, which contradicts `no16` (`false_of_coneFilterCovers`,
`H79R1ConeCover.lean`). Such a cover exists when the utility is nondecreasing in the wage at the
high actions and the temptation ratio has a measurable majorant (`false_of_majorant`). Without
that condition and without a cover it rests on `gap_noConeCover`. See
`notas/H79R1-gap-farActions.md`, sections 16.5, 16.8, 16.10, 16.12 and 16.13. -/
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
    (hpay : M.RouteEIWitness s a)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a)
    (hIT : ¬ M.IntegratedTemptationBounded s a)
    (hCD : ¬ M.ConeDirectionAvailable s a)
    (hFB : ¬ M.ConeFirstBestAvailable s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν = 0
  · exact gap_coneRZero M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl hSB hHU hBC hIT
      hCD hFB hR0
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : GeneralSignalModel.AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb,
    hinterior, hband, hG, hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf,
    hDA, hAD, hDc⟩
  by_cases hmaj : (∀ b ∈ M.A, a < b → ∀ w, 0 ≤ deriv (fun w => M.H w b) w) ∧
      M.TemptationRatioMajorized s a
  · exact (H.false_of_majorant hCD hFB hR0 hmaj.1 hmaj.2).elim
  by_cases hcov : M.ConeFilterCovers s a
  · exact (H.false_of_coneFilterCovers hCD hFB hR0 hcov).elim
  · exact gap_noConeCover M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA
      hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl hSB hHU hBC hIT
      hCD hFB hR0 hmaj hcov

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
    (hpay : M.RouteEIWitness s a)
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
      hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl hSB hHU hBC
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
    (hpay : M.RouteEIWitness s a)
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
      hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl hSB hHU hBC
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
    (hpay : M.RouteEIWitness s a)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a)
    (hBC : ¬ M.BelowCliffMass s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hIT : M.IntegratedTemptationBounded s a
  · exact M.lci_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2
      hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hIT
  · exact gap_temptationUnbounded M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband
      hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl hSB hHU hBC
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
    (hpay : M.RouteEIWitness s a)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) (hHU : ¬ M.PayCeilingUnattractive s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hBC : M.BelowCliffMass s a
  · exact M.lcm_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hBC
  · exact gap_payTouchesCliff M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl hSB hHU hBC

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
    (hpay : M.RouteEIWitness s a)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a)
    (hSB : ¬ M.SafeInformativeBand s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hHU : M.PayCeilingUnattractive s a
  · exact M.lch_dominates hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hHU
  · exact gap_highActionsAttractive M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl hSB hHU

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
    (hpay : M.RouteEIWitness s a)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) (hcl : ¬ CliffAtOrBelowMinPay M a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hSB : M.SafeInformativeBand s a
  · exact M.lc_dominates_of_safeBand hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRI hSB
  · exact gap_noSafeBand M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl hSB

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
    (hpay : M.RouteEIWitness s a)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hRF : ¬ M.auxR1RouteF a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  by_cases hcl : CliffAtOrBelowMinPay M a
  · exact M.lc_dominates_of_routeFAbove hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE
      (routeFAbove_of_cliff M hconc hH2 hA (interior_subset hinterior) hcl) hRI
  · exact gap_cliffAboveMinPay M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF hcl

/-- **OPEN — no witness for `RouteE` and `RouteI`.** The payoff is unbounded, the likelihood
ratios `f(·, b')/f(·, b)` are unbounded for actions arbitrarily close to `a`, the principal's
utility is not integrable near `a` or the upper tail of the agent's utility at `s` is not
uniformly integrable near `a` (`lcu_routeE_of_upperTail` covers the uniformly integrable case,
with no lower bound). In particular the payoff is not uniformly integrable near `a`
(`routeEIWitness_of_payoffUI`). Neither `RouteE` (upper semicontinuity of the agent's
expected utility near `a`) nor `RouteI` is known there: mass can escape to infinity, and the
Bochner integral of a non-integrable function is `0` in Mathlib. -/
theorem gap_noRouteWitness (hdens : M.Density) (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a) (hzf : M.ZeroFreeAlongActions)
    (hinf : IsInformative M.A M.ν M.f) (hW : ¬ M.RouteEIWitness s a) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  sorry

/-! ### 4. The full statement -/

/-- **`H79-R1`, candidate.** Same hypotheses and conclusion as
`Papers.Holmstrom1979.GeneralSignalModel.valuable_of_informative`. Proved by cases: with a
witness for the two routes (bounded payoff, local likelihood-ratio bound, or bounded utility
with an integrable principal), `RouteE` and `RouteI` hold; then `RouteF` closes it
(`of_routeFacts`), and otherwise it rests on `gap_farActions`. The remaining case rests on
`gap_noRouteWitness`. -/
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
  by_cases hpay : M.RouteEIWitness s a
  · obtain ⟨hRE, hRI⟩ := routeE_routeI_of_pay M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay
    by_cases hRF : M.auxR1RouteF a
    · exact of_routeFacts M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRF hRI
    · exact gap_farActions M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF
  · exact gap_noRouteWitness M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior
      hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay

/-- **`H79-R1` with a uniformly integrable payoff near `a`** (extra hypothesis, a weakening of the
reference's bounded payoff). The case without a route witness does not occur
(`routeEIWitness_of_payoffUI`), so the only debt left is `gap_noConeFirstBest`, through
`gap_farActions`. -/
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
  by_cases hRF : M.auxR1RouteF a
  · exact of_routeFacts M hdens hderiv hFa h21 hGconc s a hsb hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hRE hRF hRI
  · exact gap_farActions M hdens hderiv hFa h21 hGconc s a hsb hunique hinterior hband hG hA hconc hH2 hH1 hH1d hsep hquad hquadlb hreg hzf hinf hpay hRE hRI hRF

/-- **`H79-R1` with a uniformly integrable payoff, `R ≠ 0` and the majorant condition**
(alternative proposal, extra hypotheses; no `sorry`). Besides the reference's hypotheses (minus
`hunique`, which no step of this branch uses) it assumes:

* `hUI : PayoffUINear a`: the payoff is uniformly integrable near `a`;
* `hR0`: the principal's marginal return `R = ∫ G(x − s)·f_a` is not `0`;
* `hmono`: the agent's utility is nondecreasing in the wage at every action above `a`;
* `hM : TemptationRatioMajorized s a`: the ratio `|∂H/∂w(s, b)|·f_b / f_a` has a measurable
  majorant for the actions above `a`.

The proof replays the case analysis of `valuable_of_informative_of_payoffUI` (through
`gap_farActions` … `gap_noConeFirstBest`), closing each case with the lemma that closes it there.
At the leaf, `false_of_majorant` replaces both `gap_coneRZero` and `gap_noConeCover`. -/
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
    (hR0 : ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν ≠ 0)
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
  exact (H.false_of_majorant hCD hFB hR0 hmono hM).elim

end HolmstromProofs.H79R1
