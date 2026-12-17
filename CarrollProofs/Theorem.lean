/-
Carroll (2015), Theorem 2.3, first part (numbering of the December 2012 working paper): there is
a linear contract that maximizes the principal's guarantee. The optimal share is
`α* = √c* / √E_{F*}[y]` for a known action `(F*, c*)` maximizing (2.11), and the optimal
guarantee is `M = max_{(F,c) ∈ A₀} φ(F, c)`.

The proof combines the comparison of Appendix A (`exists_linear_ge`) with the bounds on linear
contracts in `Linear.lean`; it does not use the nontriviality assumption, which only makes the
optimal guarantee positive (`optimal_guarantee_pos`).
-/
import CarrollProofs.Linear

open Finset

namespace CarrollProofs.C15

namespace Setup

variable (S : Setup)

/-- Some share in `[0, 1]` attains `M`. -/
lemma exists_le_VP_lin : ∃ α ∈ Set.Icc (0 : ℝ) 1, S.M ≤ S.VP (lin α) := by
  obtain ⟨a, ha, hM⟩ := Finset.exists_mem_eq_sup' S.A₀_nonempty phi
  have hM' : S.M = phi a := hM
  have haAct := S.A₀_sub a ha
  have hE : 0 ≤ mean a.1 out := mean_nonneg haAct.1 S.out_nonneg
  by_cases hcE : a.2 ≤ mean a.1 out
  · rcases haAct.2.eq_or_lt with hc0 | hcpos
    · -- a costless action: the zero contract
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hM', phi_of_le hcE, ← hc0, Real.sqrt_zero, sub_zero, Real.sq_sqrt hE]
      exact S.le_VP_lin_zero ha hc0.symm
    · -- the share `√c / √E`
      have hEpos : 0 < mean a.1 out := hcpos.trans_le hcE
      have hsE := Real.sqrt_pos.2 hEpos
      have hsc := Real.sqrt_pos.2 hcpos
      have hα0 : 0 < √a.2 / √(mean a.1 out) := div_pos hsc hsE
      have hα1 : √a.2 / √(mean a.1 out) ≤ 1 := (div_le_one hsE).2 (Real.sqrt_le_sqrt hcE)
      refine ⟨_, ⟨hα0.le, hα1⟩, ?_⟩
      rw [hM', phi_of_le hcE, sq_sub_eq hcpos hcE]
      exact S.le_VP_lin hα0 hα1 ha
  · -- no known action covers its cost: `M = 0`, attained by the share `1`
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [hM', phi, if_neg hcE]
    exact S.VP_lin_nonneg le_rfl

/-- **Theorem 2.3 (first part).** Some linear contract `α y`, with `α ∈ [0, 1]`, maximizes the
principal's guarantee over all contracts; its guarantee is `M`. -/
theorem exists_optimal_linear :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, S.VP (lin α) = S.M ∧
      ∀ w : S.Y → ℝ, IsContract w → S.VP w ≤ S.VP (lin α) := by
  obtain ⟨α, hα, hlow⟩ := S.exists_le_VP_lin
  refine ⟨α, hα, le_antisymm (S.VP_lin_le_M hα.1 hα.2) hlow, fun w hw => ?_⟩
  obtain ⟨β, hβ, hwβ⟩ := S.exists_linear_ge w hw
  exact hwβ.trans ((S.VP_lin_le_M hβ.1 hβ.2).trans hlow)

/-- `φ` at a maximizer equals `M`. -/
lemma M_eq_of_max {a : Action S.Y} (ha : a ∈ S.A₀) (hmax : ∀ b ∈ S.A₀, phi b ≤ phi a) :
    S.M = phi a :=
  le_antisymm (Finset.sup'_le _ _ hmax) (S.phi_le_M ha)

/-- **The optimal share (2.11).** Let `(F*, c*) ∈ A₀` maximize `φ` and cover its cost,
`c* ≤ E_{F*}[y]`. Then the linear contract with share `α* = √c* / √E_{F*}[y]` is optimal among
all contracts, and its guarantee is `(√E_{F*}[y] - √c*)²`. (When `c* = 0` the share is `0`.)
If several known actions maximize `φ`, each gives an optimal share. -/
theorem optimal_share {a : Action S.Y} (ha : a ∈ S.A₀) (hmax : ∀ b ∈ S.A₀, phi b ≤ phi a)
    (hcE : a.2 ≤ mean a.1 out) :
    √a.2 / √(mean a.1 out) ∈ Set.Icc (0 : ℝ) 1 ∧
      S.VP (lin (√a.2 / √(mean a.1 out))) = (√(mean a.1 out) - √a.2) ^ 2 ∧
      ∀ w : S.Y → ℝ, IsContract w → S.VP w ≤ S.VP (lin (√a.2 / √(mean a.1 out))) := by
  have haAct := S.A₀_sub a ha
  have hE : 0 ≤ mean a.1 out := mean_nonneg haAct.1 S.out_nonneg
  have hM : S.M = (√(mean a.1 out) - √a.2) ^ 2 := by
    rw [S.M_eq_of_max ha hmax, phi_of_le hcE]
  have hα0 : 0 ≤ √a.2 / √(mean a.1 out) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hα1 : √a.2 / √(mean a.1 out) ≤ 1 :=
    div_le_one_of_le₀ (Real.sqrt_le_sqrt hcE) (Real.sqrt_nonneg _)
  -- the share attains `M`
  have hlow : S.M ≤ S.VP (lin (√a.2 / √(mean a.1 out))) := by
    rcases haAct.2.eq_or_lt with hc0 | hcpos
    · rw [← hc0, Real.sqrt_zero, zero_div, hM, ← hc0, Real.sqrt_zero, sub_zero,
        Real.sq_sqrt hE]
      exact S.le_VP_lin_zero ha hc0.symm
    · have hEpos : 0 < mean a.1 out := hcpos.trans_le hcE
      have hα : 0 < √a.2 / √(mean a.1 out) :=
        div_pos (Real.sqrt_pos.2 hcpos) (Real.sqrt_pos.2 hEpos)
      rw [hM, sq_sub_eq hcpos hcE]
      exact S.le_VP_lin hα hα1 ha
  have hval : S.VP (lin (√a.2 / √(mean a.1 out))) = S.M :=
    le_antisymm (S.VP_lin_le_M hα0 hα1) hlow
  refine ⟨⟨hα0, hα1⟩, hval.trans hM, fun w hw => ?_⟩
  obtain ⟨β, hβ, hwβ⟩ := S.exists_linear_ge w hw
  exact hwβ.trans ((S.VP_lin_le_M hβ.1 hβ.2).trans hlow)

/-- Under nontriviality the best linear contract earns a positive guarantee. -/
lemma M_pos (h : S.Nontrivial) : 0 < S.M := by
  obtain ⟨a, ha, hpos⟩ := h
  have hc : 0 ≤ a.2 := (S.A₀_sub a ha).2
  have hcE : a.2 ≤ mean a.1 out := by linarith
  have hlt : √a.2 < √(mean a.1 out) := Real.sqrt_lt_sqrt hc (by linarith)
  have : 0 < phi a := by
    rw [phi_of_le hcE]
    exact pow_pos (sub_pos.2 hlt) 2
  exact this.trans_le (S.phi_le_M ha)

/-- **Theorem 2.3 (first part), with nontriviality.** The optimal linear contract guarantees
the principal a positive payoff, and no contract guarantees more. -/
theorem optimal_guarantee_pos (h : S.Nontrivial) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, 0 < S.VP (lin α) ∧
      ∀ w : S.Y → ℝ, IsContract w → S.VP w ≤ S.VP (lin α) := by
  obtain ⟨α, hα, hval, hopt⟩ := S.exists_optimal_linear
  exact ⟨α, hα, hval ▸ S.M_pos h, hopt⟩

end Setup

end CarrollProofs.C15
