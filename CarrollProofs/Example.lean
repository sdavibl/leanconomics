/-
A concrete instance of Carroll (2015), to show the hypotheses are satisfiable: outputs
`Y = {0, 1}` and a single known action that produces `1` for sure at cost `1/4`. The formula
(2.11) gives the optimal share `α* = √(1/4) / √1 = 1/2` and the optimal guarantee
`(√1 - √(1/4))² = 1/4`.
-/
import CarrollProofs.Theorem

open Finset

namespace CarrollProofs.C15.Example

/-- The outputs `{0, 1}`. -/
noncomputable def exY : Finset ℝ := {0, 1}

lemma one_mem : (1 : ℝ) ∈ exY := by simp [exY]

/-- The output `1`. -/
noncomputable def top : exY := ⟨1, one_mem⟩

/-- The known action: output `1` for sure, at cost `1/4`. -/
noncomputable def exAction : Action exY := (Pi.single top 1, 1 / 4)

lemma exAction_mem : exAction ∈ Actions exY := ⟨single_mem_stdSimplex ℝ top, by norm_num [exAction]⟩

lemma exAction_snd : exAction.2 = 1 / 4 := rfl

lemma mean_out_exAction : mean exAction.1 out = 1 := by
  show mean (Pi.single top 1) out = 1
  rw [mean_single]
  rfl

/-- The model with `Y = {0, 1}` and `A₀ = {(δ₁, 1/4)}`. -/
noncomputable abbrev exSetup : Setup where
  Y := exY
  zero_mem := by simp [exY]
  nonneg := by
    intro y hy
    simp only [exY, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  A₀ := {exAction}
  A₀_nonempty := Finset.singleton_nonempty _
  A₀_sub := by
    intro a ha
    rw [Finset.mem_singleton.1 ha]
    exact exAction_mem

lemma exSetup_nontrivial : exSetup.Nontrivial :=
  ⟨exAction, Finset.mem_singleton_self _, by rw [mean_out_exAction, exAction_snd]; norm_num⟩

lemma sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The best value of a linear contract is `1/4`. -/
lemma exSetup_M : exSetup.M = 1 / 4 := by
  show ({exAction} : Finset (Action exY)).sup' (Finset.singleton_nonempty _) phi = 1 / 4
  rw [Finset.sup'_singleton,
    phi_of_le (by rw [mean_out_exAction, exAction_snd]; norm_num),
    mean_out_exAction, exAction_snd, Real.sqrt_one, sqrt_quarter]
  norm_num

/-- The linear contract with share `1/2` guarantees exactly `1/4`. -/
lemma exSetup_VP_half : exSetup.VP (lin (1 / 2)) = 1 / 4 := by
  refine le_antisymm ((exSetup.VP_lin_le_M (by norm_num) (by norm_num)).trans_eq exSetup_M) ?_
  have h := exSetup.le_VP_lin (α := 1 / 2) (by norm_num) (by norm_num)
    (a₀ := exAction) (Finset.mem_singleton_self _)
  rw [mean_out_exAction, exAction_snd] at h
  norm_num at h ⊢
  linarith

/-- In the example the linear contract with share `1/2` is optimal among all contracts. -/
theorem exSetup_optimal (w : exSetup.Y → ℝ) (hw : IsContract w) :
    exSetup.VP w ≤ exSetup.VP (lin (1 / 2)) := by
  obtain ⟨α, _, hval, hopt⟩ := exSetup.exists_optimal_linear
  rw [exSetup_VP_half, ← exSetup_M, ← hval]
  exact hopt w hw

end CarrollProofs.C15.Example
