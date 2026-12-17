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
-- Lemma 2.2: exact guarantee of linear contracts, (2.1)/(2.3), and the zero contract
#print axioms CarrollProofs.C15.Setup.VP_lin_eq
#print axioms CarrollProofs.C15.Setup.one_sub_mul_VA₀_div_eq
#print axioms CarrollProofs.C15.Setup.lemma_2_2
#print axioms CarrollProofs.C15.Setup.VP_lin_zero_eq
-- Lemma 2.1: the guarantee as the minimum (2.2), and equality at the minimizer
#print axioms CarrollProofs.C15.Setup.lemma_2_1
#print axioms CarrollProofs.C15.Setup.lemma_2_1_eq
-- Theorem 2.3, first part, and the optimal share (2.11)
#print axioms CarrollProofs.C15.Setup.exists_optimal_linear
#print axioms CarrollProofs.C15.Setup.optimal_share
#print axioms CarrollProofs.C15.Setup.optimal_guarantee_pos
-- Theorem 2.3, second part: under full support every optimal contract is linear
#print axioms CarrollProofs.C15.exists_slope
#print axioms CarrollProofs.C15.two_point
#print axioms CarrollProofs.C15.intercept_eq_zero
#print axioms CarrollProofs.C15.Setup.optimal_is_linear
-- the example `Y = {0, 1}`, `A₀ = {(δ₁, 1/4)}`
#print axioms CarrollProofs.C15.Example.exSetup_nontrivial
#print axioms CarrollProofs.C15.Example.exSetup_VP_half
#print axioms CarrollProofs.C15.Example.exSetup_optimal
-- the example with full support: `A₀ = {(uniform on {0, 1}, 1/8)}`
#print axioms CarrollProofs.C15.Example.exSetup₂_nontrivial
#print axioms CarrollProofs.C15.Example.exSetup₂_fullSupport
#print axioms CarrollProofs.C15.Example.exSetup₂_optimal_is_linear
