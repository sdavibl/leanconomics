/-
Mechanical checks. Not imported by the library; run with
`lake env lean CarrollProofs/Checks.lean` after `lake build`.

Expected: every declaration below depends only on `propext`, `Classical.choice` and
`Quot.sound` (no `sorryAx`).
-/
import CarrollProofs

-- Appendix A: every contract is weakly outperformed by a linear contract
#print axioms CarrollProofs.C15.Setup.exists_linear_ge
-- bounds on linear contracts: (2.1), the zero contract, and the upper bound by `M`
#print axioms CarrollProofs.C15.Setup.le_VP_lin
#print axioms CarrollProofs.C15.Setup.le_VP_lin_zero
#print axioms CarrollProofs.C15.Setup.VP_lin_le_M
-- Theorem 2.3, first part
#print axioms CarrollProofs.C15.Setup.exists_optimal_linear
#print axioms CarrollProofs.C15.Setup.optimal_guarantee_pos
-- the example `Y = {0, 1}`, `A₀ = {(δ₁, 1/4)}`
#print axioms CarrollProofs.C15.Example.exSetup_nontrivial
#print axioms CarrollProofs.C15.Example.exSetup_VP_half
#print axioms CarrollProofs.C15.Example.exSetup_optimal
