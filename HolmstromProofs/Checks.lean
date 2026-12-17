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
  `nmModel_principalMarginalUtilityPos` and `nmModel_majorantBranch`:
  only `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`).
* `valuable_of_informative_candidate`, `gap_farActions`, `gap_cliffAboveMinPay`,
  `gap_noSafeBand`, `gap_highActionsAttractive`, `gap_payTouchesCliff`,
  `gap_temptationUnbounded`, `gap_noConeDirection`, `gap_noConeFirstBest` and
  `gap_noRouteFacts`: also `sorryAx`, coming only from the three leaves `gap_noConeCover` (no
  majorant condition and `¬ ConeFilterCovers`, any sign of `R`), `gap_routeIDegenerate` (`RouteI`
  fails) and `gap_noRouteE` (`RouteI` holds, `RouteE` fails).
* `valuable_of_informative_of_routeFacts` and `valuable_of_informative_of_payoffUI`: also
  `sorryAx`, coming only from `gap_noConeCover` (their proofs do not call `gap_noRouteFacts`).
-/
import HolmstromProofs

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
