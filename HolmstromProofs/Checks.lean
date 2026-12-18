/-
Mechanical checks. Not imported by the library; run with
`lake env lean HolmstromProofs/Checks.lean` after `lake build`.

Expected:
* `of_routeFacts`, `of_boundedPayoff_of_routeF`, `of_boundedPayoff_of_compactUpperSlices`,
  `of_boundedPayoff_of_isClosed_of_bddAbove`, `routeF_not_implied_by_utility_hypotheses`,
  `H_shift_le`, `routeF_of_farUtilityBoundedBelow`, `not_farUtilityBoundedBelow_of_not_routeF`,
  `of_boundedPayoff_of_farUtilityBoundedBelow`, `lc_dominates_of_routeFAbove`,
  `routeFAbove_of_cliff`, `of_boundedPayoff_of_cliff`, `lc_dominates_of_safeBand`,
  `of_boundedPayoff_of_safeBand`, `exModel_routeFOn`, `lch_dominates`,
  `of_boundedPayoff_of_highActionUnattractive`, `of_boundedPayoff_of_payCeiling`,
  `lch_far_excluded'`, `exH_highActionUnattractive`, the `clModel_*` lemmas,
  `belowCliffMass_of_payCeiling`, `lcm_far_excluded`, `lcm_dominates` and
  `of_boundedPayoff_of_belowCliffMass`, `lcu_routeE`, `lcu_routeI`, `lcu_routeE_of_utility`,
  `lcu_routeE_of_tail`, `lcu_routeE_of_upperTail`, `aux_H_antitoneOn`,
  `principalIntegrableNear_of_moment`, `upperTailUI_of_payoffUI`, `routeEIWitness_of_payoffUI`,
  `lcu_routeE_routeI`, `clModel_utilityBoundedNear`, `routeE_routeI_of_pay`, `lci_delta_le`,
  `lci_far_excluded`, `lci_dominates`, `cone_alternative`, `aux_cone_indicator_mem`,
  `aux_cone_trichotomy`, `lcFarExcl.toPos`, `lc_dominates_caseA'`, `lc_dominates_caseC'`,
  `lcz_sigma_le`, `lcz_delta_le`, `lcz_far_excluded`, `lcz_dominates_caseA`,
  `lcz_coneDirection`, `lcz_dominates`, `lcz_mrs_pos`, `coneCertificate_cases`,
  `noConeDirection_cases`, `aux_cone_offZ_direction`, `lcz_dominates_caseC`,
  `lcz_offZ_direction`, `lcz_dominates_caseC_neg`, `lcz_dominates_firstBest`, `noCone_score`,
  `coneWeight_anti`, `coneWeight_inter_le`, `coneTemptationBounded_empty_iff`,
  `coneTemptationBounded_mono`, `coneTemptationBounded_inter`, `noCone_score_inter`,
  `coneAccInter_subset`, `coneAccInter_antitone`, `coneAccInter_mem`,
  `eq16At_of_antitone_scores`, `eq16At_of_coneFilterCovers`, `false_of_coneFilterCovers`,
  `coneTemptationBounded_univ_of_mono`, `coneTemptationBounded_of_majorant`,
  `coneFilterCovers_of_majorant`, `false_of_majorant`, the subcase `R = 0`
  `noCone_score_or_firstBest`, `false_of_coneFilterCovers_of_RZero`,
  `false_of_coneFilterCovers_all`, `false_of_majorant_all`, the route facts
  `agentIntegrable_near_of_quad` and `not_routeI_iff`, the corollaries
  `valuable_of_informative_of_routeFacts_of_majorant` (alternative proposal: `RouteE`, `RouteI`
  and the majorant condition) and `valuable_of_informative_of_payoffUI_of_majorant` (payoff UI and
  the majorant condition), and the normal example `nm_density`, `nm_mono`, `nm_majorized`,
  `nm_payoffUI`, `nm_R_pos`, `nmModel_principalConcave`,
  `nmModel_principalMarginalUtilityPos` and `nmModel_majorantBranch`, the stable profile
  (`H79R1Stable.lean`) `four_alternative`, `aux_four_alternative`, `lcs_expand`,
  `lcs_real_bound`, `lcs_weight_integrable`, `lcs_weight_integrableOn`, `lcs_delta_le`,
  `lcs_far_excluded`, `lcs_dominates_caseA`, `lcs_direction_or_certificate`, `lcs_not_score`,
  `lcs_certificate_cases`, `lcs_borch_dominates_or_spanned`, `lcs_dominates_or_spanned`,
  `lcs_spanned_payoffOnly`, `lcs_temptationSlackBounded_of_zero`, `lcs_dominates`,
  `temptationProfileStable_of_bounded`,
  `lcs_dominates_of_notSpanned`,
  `lcs_profile_nonzero` and the corollary `valuable_of_informative_of_routeFacts_of_stableProfile`,
  the slack bound (`H79R1Slack.lean`) `temptationSlackBounded_of_integrated`, `lct_far_excluded`,
  `lct_dominates` and the corollary `valuable_of_informative_of_routeFacts_of_slack`, the moving
  action (`H79R1Move.lean`) `lcm_dominates_move`, `lcm_direction_or_certificate`,
  `lcm_rep_unique`, `lcm_dominates_or_knife`, `lcm_dominates_of_notKnife` and the corollary
  `valuable_of_informative_of_routeFacts_of_notKnife`, ordered risk aversion
  (`H79R1Ordered.lean`) `lco_real_bound`, `lco_delta_le`, `lco_far_excluded`,
  `lco_move_direction`, `lco_dominates_flat`, `lco_dominates_of_flat`,
  `riskAversionOrderedAbove_of_separable` and the corollary
  `valuable_of_informative_of_routeFacts_of_orderedFlat`, and unattractive far distributions
  (`H79R1FarDist.lean`) `lcd_pointwise_le`, `lcd_far_excluded`, `lcd_dominates` and the corollary
  `valuable_of_informative_of_routeFacts_of_farDist`:
  only `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`).
* `valuable_of_informative_candidate`, `gap_farActions`, `gap_cliffAboveMinPay`,
  `gap_noSafeBand`, `gap_highActionsAttractive`, `gap_payTouchesCliff`,
  `gap_temptationUnbounded`, `gap_noConeDirection`, `gap_noConeFirstBest`, `gap_noConeCover`,
  `gap_stableSpanned`, `gap_temptationOutrunsSlack`, `gap_knifeEdge`, `gap_knifeEdgeCore` and
  `gap_noRouteFacts`: also `sorryAx`, coming only from the three leaves
  `gap_farDistributionAttractive` (no majorant condition, `¬ ConeFilterCovers`, any sign of `R`,
  every stable temptation profile spanned by the three weights at `a` and knife-edge, the
  temptation not bounded by the utility slack, no ordered risk aversion with a flat profile, and
  far distributions attractive under every fixed action), `gap_routeIDegenerate` (`RouteI`
  fails) and `gap_noRouteE` (`RouteI` holds, `RouteE` fails).
* `valuable_of_informative_of_routeFacts` and `valuable_of_informative_of_payoffUI`: also
  `sorryAx`, coming only from `gap_farDistributionAttractive`.
* Dependency checks (at the end of the file): the two corollaries above do **not** depend on
  `gap_noRouteFacts`, `gap_routeIDegenerate` or `gap_noRouteE`, and they do depend on
  `gap_farDistributionAttractive`; `valuable_of_informative_candidate` depends on all four (positive
  control); `gap_noConeCover` uses `lcs_dominates_of_notSpanned` and `gap_stableSpanned`;
  `gap_stableSpanned` uses `lct_dominates` and `gap_temptationOutrunsSlack`;
  `gap_temptationOutrunsSlack` uses `lcm_dominates_of_notKnife` and `gap_knifeEdge`; the
  corollaries `…_of_stableProfile`, `…_of_slack` and `…_of_notKnife` do not depend on
  `gap_knifeEdge`; `gap_knifeEdge` uses `lco_dominates_of_flat` and `gap_knifeEdgeCore`;
  `gap_knifeEdgeCore` uses `lcd_dominates` and `gap_farDistributionAttractive`; the corollaries
  `…_of_orderedFlat` and `…_of_farDist` do not depend on `gap_farDistributionAttractive`.
* The official corrected R1 (18/12), `valuable_of_informative_corrected` and
  `valuable_of_informative_corrected_of_boundedPayoff`: only `propext`, `Classical.choice`,
  `Quot.sound`; checked to depend on neither `sorryAx` nor any open leaf. As a control, the
  reference's `valuable_of_informative` is checked to depend on `sorryAx`.
  Each `#assert_*` command walks the constants used, transitively, by the types and values of
  the declaration, and fails with an error if the expectation is wrong.
-/
import HolmstromProofs

open Lean Elab Command in
/-- Whether the constant `a` uses the constant `b`, transitively through types and values. -/
def checksDependsOn (env : Environment) (a b : Name) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[a]
  let mut found := false
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == b then
      found := true
      break
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do todo := todo.push c
      let val? : Option Expr := match ci with
        | .thmInfo v => some v.value
        | .defnInfo v => some v.value
        | .opaqueInfo v => some v.value
        | _ => none
      if let some v := val? then
        for c in v.getUsedConstants do todo := todo.push c
  return found

open Lean Elab Command in
/-- `#assert_depends a on b`: fails unless `a` uses `b`. -/
elab "#assert_depends " a:ident " on " b:ident : command => do
  let env ← getEnv
  let na ← liftCoreM (realizeGlobalConstNoOverload a)
  let nb ← liftCoreM (realizeGlobalConstNoOverload b)
  if checksDependsOn env na nb then logInfo m!"{na} depends on {nb}"
  else throwError "{na} does NOT depend on {nb}"

open Lean Elab Command in
/-- `#assert_not_depends a on b`: fails if `a` uses `b`. -/
elab "#assert_not_depends " a:ident " on " b:ident : command => do
  let env ← getEnv
  let na ← liftCoreM (realizeGlobalConstNoOverload a)
  let nb ← liftCoreM (realizeGlobalConstNoOverload b)
  if checksDependsOn env na nb then throwError "{na} depends on {nb}"
  else logInfo m!"{na} does not depend on {nb}"

#print axioms HolmstromProofs.H79R1.of_routeFacts
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_routeF
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_compactUpperSlices
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_isClosed_of_bddAbove
#print axioms HolmstromProofs.H79R1.valuable_of_informative_candidate
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_majorant
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_payoffUI
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_payoffUI_of_majorant
#print axioms HolmstromProofs.H79R1RouteF.routeF_not_implied_by_utility_hypotheses
#print axioms HolmstromProofs.H79R1.H_shift_le
#print axioms HolmstromProofs.H79R1.routeF_of_farUtilityBoundedBelow
#print axioms HolmstromProofs.H79R1.not_farUtilityBoundedBelow_of_not_routeF
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_farUtilityBoundedBelow
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lc_dominates_of_routeFAbove
#print axioms HolmstromProofs.H79R1.routeFAbove_of_cliff
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_cliff
#print axioms HolmstromProofs.H79R1.gap_farActions
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lc_dominates_of_safeBand
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_safeBand
#print axioms HolmstromProofs.H79R1.exModel_routeFOn
#print axioms HolmstromProofs.H79R1.gap_cliffAboveMinPay
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lch_dominates
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_highActionUnattractive
#print axioms HolmstromProofs.H79R1.exH_highActionUnattractive
#print axioms HolmstromProofs.H79R1.gap_noSafeBand
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_payCeiling
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lch_far_excluded'
#print axioms HolmstromProofs.H79R1CliffModel.clModel_agentRiskAverse
#print axioms HolmstromProofs.H79R1CliffModel.clModel_marginalDisutilityPos
#print axioms HolmstromProofs.H79R1CliffModel.clModel_isPreconnected
#print axioms HolmstromProofs.H79R1CliffModel.clModel_not_routeF
#print axioms HolmstromProofs.H79R1CliffModel.clModel_not_cliffAtOrBelowMinPay
#print axioms HolmstromProofs.H79R1CliffModel.clModel_routeFOn
#print axioms HolmstromProofs.H79R1CliffModel.clModel_H_gt
#print axioms HolmstromProofs.H79R1CliffModel.clModel_not_payCeiling
#print axioms HolmstromProofs.H79R1CliffModel.clModel_belowCliffMass
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.belowCliffMass_of_payCeiling
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcm_far_excluded
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcm_dominates
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_belowCliffMass
#print axioms HolmstromProofs.H79R1.gap_highActionsAttractive
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcu_routeE
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcu_routeI
#print axioms HolmstromProofs.H79R1.routeE_routeI_of_pay
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcu_routeE_of_utility
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcu_routeE_of_tail
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcu_routeE_of_upperTail
#print axioms Papers.Holmstrom1979.GeneralSignalModel.aux_H_antitoneOn
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.principalIntegrableNear_of_moment
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.upperTailUI_of_payoffUI
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.routeEIWitness_of_payoffUI
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcu_routeE_routeI
#print axioms HolmstromProofs.H79R1CliffModel.clModel_utilityBoundedNear
#print axioms HolmstromProofs.H79R1.gap_noRouteFacts
#print axioms HolmstromProofs.H79R1.gap_routeIDegenerate
#print axioms HolmstromProofs.H79R1.gap_noRouteE
#print axioms Papers.Holmstrom1979.GeneralSignalModel.agentIntegrable_near_of_quad
#print axioms Papers.Holmstrom1979.GeneralSignalModel.not_routeI_iff
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lci_delta_le
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lci_far_excluded
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lci_dominates
#print axioms HolmstromProofs.H79R1.gap_payTouchesCliff
#print axioms HolmstromProofs.H79R1.gap_temptationUnbounded
#print axioms HolmstromProofs.H79R1.cone_alternative
#print axioms Papers.Holmstrom1979.aux_cone_indicator_mem
#print axioms Papers.Holmstrom1979.aux_cone_trichotomy
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcFarExcl.toPos
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lc_dominates_caseA'
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lc_dominates_caseC'
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_sigma_le
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_delta_le
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_far_excluded
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_dominates_caseA
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_coneDirection
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcz_dominates
#print axioms HolmstromProofs.H79R1.gap_noConeDirection
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_mrs_pos
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.coneCertificate_cases
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.noConeDirection_cases
#print axioms Papers.Holmstrom1979.aux_cone_offZ_direction
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_dominates_caseC
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_offZ_direction
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcz_dominates_firstBest
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.noCone_score
#print axioms HolmstromProofs.H79R1.gap_noConeFirstBest
#print axioms HolmstromProofs.H79R1.gap_noConeCover
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcz_dominates_caseC_neg
#print axioms Papers.Holmstrom1979.GeneralSignalModel.coneWeight_anti
#print axioms Papers.Holmstrom1979.GeneralSignalModel.coneWeight_inter_le
#print axioms Papers.Holmstrom1979.GeneralSignalModel.coneTemptationBounded_empty_iff
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.coneTemptationBounded_mono
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.coneTemptationBounded_inter
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.noCone_score_inter
#print axioms Papers.Holmstrom1979.GeneralSignalModel.coneAccInter_subset
#print axioms Papers.Holmstrom1979.GeneralSignalModel.coneAccInter_antitone
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.coneAccInter_mem
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.eq16At_of_coneFilterCovers
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.false_of_coneFilterCovers
#print axioms Papers.Holmstrom1979.GeneralSignalModel.coneTemptationBounded_univ_of_mono
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.coneTemptationBounded_of_majorant
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.coneFilterCovers_of_majorant
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.false_of_majorant
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.eq16At_of_antitone_scores
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.noCone_score_or_firstBest
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.false_of_coneFilterCovers_of_RZero
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.false_of_coneFilterCovers_all
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.false_of_majorant_all
#print axioms HolmstromProofs.H79R1NormalModel.nm_density
#print axioms HolmstromProofs.H79R1NormalModel.nm_mono
#print axioms HolmstromProofs.H79R1NormalModel.nm_majorized
#print axioms HolmstromProofs.H79R1NormalModel.nm_payoffUI
#print axioms HolmstromProofs.H79R1NormalModel.nm_R_pos
#print axioms HolmstromProofs.H79R1NormalModel.nmModel_principalConcave
#print axioms HolmstromProofs.H79R1NormalModel.nmModel_principalMarginalUtilityPos
#print axioms HolmstromProofs.H79R1NormalModel.nmModel_majorantBranch
#print axioms Papers.Holmstrom1979.GeneralSignalModel.principalIntegrableNear_of_routeI
#print axioms Papers.Holmstrom1979.GeneralSignalModel.routeI_iff_principalIntegrableNear
#print axioms HolmstromProofs.H79R1EscapeModel.esModel_density
#print axioms HolmstromProofs.H79R1EscapeModel.esModel_not_payoffUI
#print axioms HolmstromProofs.H79R1EscapeModel.esModel_routeFactsMajorantBranch
#print axioms HolmstromProofs.H79R1.four_alternative
#print axioms Papers.Holmstrom1979.aux_four_alternative
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_expand
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_real_bound
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_weight_integrable
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_weight_integrableOn
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_delta_le
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_far_excluded
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_dominates_caseA
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_direction_or_certificate
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_not_score
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_certificate_cases
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_borch_dominates_or_spanned
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_dominates_or_spanned
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_spanned_payoffOnly
#print axioms
  Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcs_temptationSlackBounded_of_zero
#print axioms Papers.Holmstrom1979.GeneralSignalModel.temptationProfileStable_of_bounded
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcs_dominates
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcs_dominates_of_notSpanned
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcs_profile_nonzero
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_stableProfile
#print axioms HolmstromProofs.H79R1.gap_stableSpanned
#print axioms Papers.Holmstrom1979.GeneralSignalModel.temptationSlackBounded_of_integrated
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lct_far_excluded
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lct_dominates
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_slack
#print axioms HolmstromProofs.H79R1.gap_temptationOutrunsSlack
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcm_dominates_move
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcm_direction_or_certificate
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcm_rep_unique
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcm_dominates_or_knife
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcm_dominates_of_notKnife
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_notKnife
#print axioms HolmstromProofs.H79R1.gap_knifeEdge
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lco_real_bound
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lco_delta_le
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lco_far_excluded
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lco_move_direction
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lco_dominates_flat
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lco_dominates_of_flat
#print axioms Papers.Holmstrom1979.GeneralSignalModel.riskAversionOrderedAbove_of_separable
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_orderedFlat
#print axioms HolmstromProofs.H79R1.gap_knifeEdgeCore
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcd_pointwise_le
#print axioms Papers.Holmstrom1979.GeneralSignalModel.AuxR1Setup.lcd_far_excluded
#print axioms Papers.Holmstrom1979.GeneralSignalModel.lcd_dominates
#print axioms HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_farDist
#print axioms HolmstromProofs.H79R1.gap_farDistributionAttractive

/-! ### Dependency checks -/

#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts on
  HolmstromProofs.H79R1.gap_noRouteFacts
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts on
  HolmstromProofs.H79R1.gap_routeIDegenerate
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts on
  HolmstromProofs.H79R1.gap_noRouteE
#assert_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts on
  HolmstromProofs.H79R1.gap_farDistributionAttractive
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_payoffUI on
  HolmstromProofs.H79R1.gap_noRouteFacts
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_payoffUI on
  HolmstromProofs.H79R1.gap_routeIDegenerate
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_payoffUI on
  HolmstromProofs.H79R1.gap_noRouteE
#assert_depends HolmstromProofs.H79R1.valuable_of_informative_of_payoffUI on
  HolmstromProofs.H79R1.gap_farDistributionAttractive
#assert_depends HolmstromProofs.H79R1.valuable_of_informative_candidate on
  HolmstromProofs.H79R1.gap_noRouteFacts
#assert_depends HolmstromProofs.H79R1.valuable_of_informative_candidate on
  HolmstromProofs.H79R1.gap_routeIDegenerate
#assert_depends HolmstromProofs.H79R1.valuable_of_informative_candidate on
  HolmstromProofs.H79R1.gap_noRouteE
#assert_depends HolmstromProofs.H79R1.valuable_of_informative_candidate on
  HolmstromProofs.H79R1.gap_farDistributionAttractive
#assert_depends HolmstromProofs.H79R1.gap_noConeCover on
  Papers.Holmstrom1979.GeneralSignalModel.lcs_dominates_of_notSpanned
#assert_depends HolmstromProofs.H79R1.gap_noConeCover on
  HolmstromProofs.H79R1.gap_stableSpanned
#assert_depends HolmstromProofs.H79R1.gap_stableSpanned on
  Papers.Holmstrom1979.GeneralSignalModel.lct_dominates
#assert_depends HolmstromProofs.H79R1.gap_stableSpanned on
  HolmstromProofs.H79R1.gap_temptationOutrunsSlack
#assert_depends HolmstromProofs.H79R1.gap_temptationOutrunsSlack on
  Papers.Holmstrom1979.GeneralSignalModel.lcm_dominates_of_notKnife
#assert_depends HolmstromProofs.H79R1.gap_temptationOutrunsSlack on
  HolmstromProofs.H79R1.gap_knifeEdge
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_stableProfile on
  HolmstromProofs.H79R1.gap_knifeEdge
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_slack on
  HolmstromProofs.H79R1.gap_knifeEdge
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_notKnife on
  HolmstromProofs.H79R1.gap_knifeEdge
#assert_depends HolmstromProofs.H79R1.gap_knifeEdge on
  Papers.Holmstrom1979.GeneralSignalModel.lco_dominates_of_flat
#assert_depends HolmstromProofs.H79R1.gap_knifeEdge on
  HolmstromProofs.H79R1.gap_knifeEdgeCore
#assert_depends HolmstromProofs.H79R1.gap_knifeEdgeCore on
  Papers.Holmstrom1979.GeneralSignalModel.lcd_dominates
#assert_depends HolmstromProofs.H79R1.gap_knifeEdgeCore on
  HolmstromProofs.H79R1.gap_farDistributionAttractive
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_orderedFlat on
  HolmstromProofs.H79R1.gap_farDistributionAttractive
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_of_routeFacts_of_farDist on
  HolmstromProofs.H79R1.gap_farDistributionAttractive

-- The official corrected R1 (since 18/12): no `sorry` anywhere below it, and none of the open leaves.
#print axioms HolmstromProofs.H79R1.valuable_of_informative_corrected
#print axioms HolmstromProofs.H79R1.valuable_of_informative_corrected_of_boundedPayoff
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_corrected on sorryAx
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_corrected_of_boundedPayoff on
  sorryAx
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_corrected on
  HolmstromProofs.H79R1.gap_farDistributionAttractive
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_corrected on
  HolmstromProofs.H79R1.gap_routeIDegenerate
#assert_not_depends HolmstromProofs.H79R1.valuable_of_informative_corrected on
  HolmstromProofs.H79R1.gap_noRouteE
-- Sanity check of the checker itself: the reference statement does use `sorryAx`.
#assert_depends Papers.Holmstrom1979.GeneralSignalModel.valuable_of_informative on sorryAx

-- H79-P3 (since 18/12): the corrected Proposition 3 with a light principal tail, and with a
-- bounded payoff. No `sorry`, and not through the reference's open residual.
#print axioms HolmstromProofs.H79P3.principalTopLight_of_boundedPayoff
#print axioms HolmstromProofs.H79P3.not_dominates_of_noninformative_of_topLight
#print axioms HolmstromProofs.H79P3.valuable_iff_informative_of_topLight
#print axioms HolmstromProofs.H79P3.valuable_iff_informative_of_boundedPayoff
#assert_not_depends HolmstromProofs.H79P3.valuable_iff_informative_of_topLight on sorryAx
#assert_not_depends HolmstromProofs.H79P3.valuable_iff_informative_of_boundedPayoff on sorryAx
#assert_not_depends HolmstromProofs.H79P3.valuable_iff_informative_of_topLight on
  Papers.Holmstrom1979.SignalModel.aux_gen_ce_integrable_residual_unconfined
-- Controls: the reference's Proposition 3 goes through the residual, and so uses `sorryAx`.
#assert_depends Papers.Holmstrom1979.SignalModel.valuable_iff_informative on
  Papers.Holmstrom1979.SignalModel.aux_gen_ce_integrable_residual_unconfined
#assert_depends Papers.Holmstrom1979.SignalModel.valuable_iff_informative on sorryAx

-- H79-R4-P-conc (since 18/12): the corrected Remarks (4) with a light principal tail, and with a
-- bounded payoff. No `sorry`, and not through the reference's open residual.
#print axioms HolmstromProofs.H79R4.not_dominates_given_of_noninformativeGiven_of_topLight
#print axioms HolmstromProofs.H79R4.valuable_given_iff_informative_given_of_topLight
#print axioms HolmstromProofs.H79R4.valuable_given_iff_informative_given_of_boundedPayoff
#assert_not_depends HolmstromProofs.H79R4.valuable_given_iff_informative_given_of_topLight on
  sorryAx
#assert_not_depends HolmstromProofs.H79R4.valuable_given_iff_informative_given_of_boundedPayoff on
  sorryAx
#assert_not_depends HolmstromProofs.H79R4.valuable_given_iff_informative_given_of_topLight on
  Papers.Holmstrom1979.SignalModel.aux_r4_ce_integrable_residual_unconfined
-- Controls: the reference's Remarks (4) goes through the residual, and so uses `sorryAx`.
#assert_depends Papers.Holmstrom1979.SignalModel.valuable_given_iff_informative_given_of_riskAverse
  on Papers.Holmstrom1979.SignalModel.aux_r4_ce_integrable_residual_unconfined
#assert_depends Papers.Holmstrom1979.SignalModel.valuable_given_iff_informative_given_of_riskAverse
  on sorryAx
