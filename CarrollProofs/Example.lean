/-
A concrete instance of Carroll (2015), to show the hypotheses are satisfiable: outputs
`Y = {0, 1}` and a single known action that produces `1` for sure at cost `1/4`. The formula
(2.11) gives the optimal share `α* = √(1/4) / √1 = 1/2` and the optimal guarantee
`(√1 - √(1/4))² = 1/4`.
-/
import CarrollProofs.Uniqueness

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

/-! ### A second example, with full support

The known action is uniform on `{0, 1}` at cost `1/8`. It satisfies nontriviality and the
full-support condition, so the second part of Theorem 2.3 applies: every optimal contract is
linear. -/

lemma sum_exY (f : ℝ → ℝ) : ∑ i : exY, f i = f 0 + f 1 := by
  rw [Finset.sum_coe_sort exY f, exY, Finset.sum_pair (by norm_num)]

/-- The known action of the second example: uniform on `{0, 1}`, at cost `1/8`. -/
noncomputable def exAction₂ : Action exY := (fun _ => 1 / 2, 1 / 8)

lemma exAction₂_mem : exAction₂ ∈ Actions exY := by
  refine ⟨⟨fun _ => by norm_num [exAction₂], ?_⟩, by norm_num [exAction₂]⟩
  exact (sum_exY fun _ => 1 / 2).trans (by norm_num)

lemma mean_out_exAction₂ : mean exAction₂.1 out = 1 / 2 :=
  (sum_exY fun x => 1 / 2 * x).trans (by norm_num)

/-- The model with `Y = {0, 1}` and `A₀ = {(uniform, 1/8)}`. -/
noncomputable abbrev exSetup₂ : Setup where
  Y := exY
  zero_mem := by simp [exY]
  nonneg := by
    intro y hy
    simp only [exY, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  A₀ := {exAction₂}
  A₀_nonempty := Finset.singleton_nonempty _
  A₀_sub := by
    intro a ha
    rw [Finset.mem_singleton.1 ha]
    exact exAction₂_mem

lemma exSetup₂_nontrivial : exSetup₂.Nontrivial :=
  ⟨exAction₂, Finset.mem_singleton_self _, by
    rw [mean_out_exAction₂]
    show (0 : ℝ) < 1 / 2 - 1 / 8
    norm_num⟩

lemma exSetup₂_fullSupport : exSetup₂.FullSupport := by
  intro a ha _ i
  rw [Finset.mem_singleton.1 ha]
  show (0 : ℝ) < 1 / 2
  norm_num

/-- In the second example every optimal contract is linear. -/
theorem exSetup₂_optimal_is_linear (w : exSetup₂.Y → ℝ) (hw : IsContract w)
    (hopt : ∀ w' : exSetup₂.Y → ℝ, IsContract w' → exSetup₂.VP w' ≤ exSetup₂.VP w) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, w = lin α :=
  exSetup₂.optimal_is_linear exSetup₂_nontrivial exSetup₂_fullSupport w hw hopt

end CarrollProofs.C15.Example
