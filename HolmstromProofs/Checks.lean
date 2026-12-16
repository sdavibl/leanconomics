/-
Mechanical checks. Not imported by the library; run with
`lake env lean HolmstromProofs/Checks.lean` after `lake build`.

Expected:
* `of_routeFacts`, `of_boundedPayoff_of_routeF`, `of_boundedPayoff_of_compactUpperSlices`,
  `of_boundedPayoff_of_isClosed_of_bddAbove` and `routeF_not_implied_by_utility_hypotheses`:
  only `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`).
* `valuable_of_informative_candidate`: also `sorryAx`, coming only from `gap_farActions` and
  `gap_unboundedPayoff`.
-/
import HolmstromProofs

#print axioms HolmstromProofs.H79R1.of_routeFacts
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_routeF
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_compactUpperSlices
#print axioms HolmstromProofs.H79R1.of_boundedPayoff_of_isClosed_of_bddAbove
#print axioms HolmstromProofs.H79R1.valuable_of_informative_candidate
#print axioms HolmstromProofs.H79R1RouteF.routeF_not_implied_by_utility_hypotheses
