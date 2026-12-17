/-
The agent's choice and the principal's guarantee in Carroll (2015), Section 2.2: in a compact
technology the agent has an optimal action, `V_P(w|A)` is bounded, and the guarantee `V_P(w)` is
squeezed by technologies of the form `A₀` and `A₀ ∪ {a}`.
-/
import CarrollProofs.Model

open Finset

namespace CarrollProofs.C15

variable {Y : Finset ℝ}

lemma continuous_agentU (w : Y → ℝ) : Continuous (agentU w) := by
  unfold agentU mean
  exact (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul continuous_const).sub continuous_snd

/-- In a nonempty compact technology the agent's choice set is nonempty. -/
lemma best_nonempty (w : Y → ℝ) {A : Set (Action Y)} (hA : IsCompact A) (hne : A.Nonempty) :
    (best w A).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn hne (continuous_agentU w).continuousOn
  exact ⟨x, hx, fun b hb => isMaxOn_iff.1 hmax b hb⟩

/-- A bound on the principal's payoff from any feasible action. -/
def bound (w : Y → ℝ) : ℝ := ∑ i : Y, |out i| + ∑ i, |w i|

lemma abs_principalU_le (w : Y → ℝ) {a : Action Y} (ha : a ∈ Actions Y) :
    |principalU w a| ≤ bound w :=
  (abs_sub _ _).trans (add_le_add (abs_mean_le ha.1 out) (abs_mean_le ha.1 w))

lemma principalU_bddAbove (w : Y → ℝ) {A : Set (Action Y)} (hA : A ⊆ Actions Y) :
    BddAbove (principalU w '' best w A) :=
  ⟨bound w, by
    rintro _ ⟨a, ha, rfl⟩
    exact (le_abs_self _).trans (abs_principalU_le w (hA ha.1))⟩

lemma le_VPA {w : Y → ℝ} {A : Set (Action Y)} (hA : A ⊆ Actions Y) {a : Action Y}
    (ha : a ∈ best w A) : principalU w a ≤ VPA w A :=
  le_csSup (principalU_bddAbove w hA) ⟨a, ha, rfl⟩

lemma VPA_le {w : Y → ℝ} {A : Set (Action Y)} (hne : (best w A).Nonempty) {x : ℝ}
    (h : ∀ a ∈ best w A, principalU w a ≤ x) : VPA w A ≤ x :=
  csSup_le (hne.image _) (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)

namespace Setup

variable (S : Setup)

lemma admissible_A₀ : S.Admissible (↑S.A₀) :=
  ⟨⟨S.A₀.finite_toSet.isCompact, fun a ha => S.A₀_sub a ha⟩, subset_rfl⟩

lemma admissible_insert {a : Action S.Y} (ha : a ∈ Actions S.Y) :
    S.Admissible (↑S.A₀ ∪ {a}) :=
  ⟨⟨S.A₀.finite_toSet.isCompact.union isCompact_singleton,
    Set.union_subset (fun b hb => S.A₀_sub b hb) (Set.singleton_subset_iff.2 ha)⟩,
    Set.subset_union_left⟩

variable {S}

lemma Admissible.nonempty {A : Set (Action S.Y)} (hA : S.Admissible A) : A.Nonempty :=
  let ⟨a, ha⟩ := S.A₀_nonempty
  ⟨a, hA.2 (Finset.mem_coe.2 ha)⟩

lemma Admissible.best_nonempty {A : Set (Action S.Y)} (hA : S.Admissible A) (w : S.Y → ℝ) :
    (best w A).Nonempty :=
  C15.best_nonempty w hA.1.1 hA.nonempty

lemma Admissible.neg_bound_le {A : Set (Action S.Y)} (hA : S.Admissible A) (w : S.Y → ℝ) :
    -bound w ≤ VPA w A := by
  obtain ⟨a, ha⟩ := hA.best_nonempty w
  exact (neg_le_of_abs_le (abs_principalU_le w (hA.1.2 ha.1))).trans (le_VPA hA.1.2 ha)

variable (S)

/-- The guarantee is at most the payoff under any admissible technology. -/
lemma VP_le_VPA (w : S.Y → ℝ) {A : Set (Action S.Y)} (hA : S.Admissible A) :
    S.VP w ≤ VPA w A :=
  ciInf_le ⟨-bound w, by rintro _ ⟨B, rfl⟩; exact B.2.neg_bound_le w⟩ (⟨A, hA⟩ : {A // S.Admissible A})

/-- A lower bound valid for every admissible technology is a lower bound for the guarantee. -/
lemma le_VP (w : S.Y → ℝ) {x : ℝ} (h : ∀ A, S.Admissible A → x ≤ VPA w A) : x ≤ S.VP w :=
  haveI : Nonempty {A // S.Admissible A} := ⟨⟨_, S.admissible_A₀⟩⟩
  le_ciInf fun A => h A.1 A.2

/-- To bound the guarantee from below it is enough to exhibit, in every admissible technology,
one optimal action for the agent that gives the principal at least `x`. -/
lemma le_VP_of_exists (w : S.Y → ℝ) {x : ℝ}
    (h : ∀ A, S.Admissible A → ∃ a ∈ best w A, x ≤ principalU w a) : x ≤ S.VP w :=
  S.le_VP w fun A hA =>
    let ⟨_, ha, hx⟩ := h A hA
    hx.trans (le_VPA hA.1.2 ha)

/-- Nature adds the action `a`: the guarantee is at most what the principal gets from the
agent's optimal actions in `A₀ ∪ {a}`. -/
lemma VP_le_of_insert (w : S.Y → ℝ) {a : Action S.Y} (ha : a ∈ Actions S.Y) {x : ℝ}
    (h : ∀ b ∈ best w (↑S.A₀ ∪ {a}), principalU w b ≤ x) : S.VP w ≤ x :=
  (S.VP_le_VPA w (S.admissible_insert ha)).trans
    (VPA_le ((S.admissible_insert ha).best_nonempty w) h)

/-- If nature adds an action `a` that the agent strictly prefers to every known action, the
guarantee is at most the principal's payoff from `a`. -/
lemma VP_le_of_strict (w : S.Y → ℝ) {a : Action S.Y} (ha : a ∈ Actions S.Y)
    (h : ∀ b ∈ S.A₀, agentU w b < agentU w a) : S.VP w ≤ principalU w a := by
  refine S.VP_le_of_insert w ha fun b hb => ?_
  rcases hb.1 with hb' | hb'
  · exact absurd (hb.2 a (Or.inr rfl)) (not_le.2 (h b hb'))
  · rw [Set.mem_singleton_iff.1 hb']

/-- Under the known technology `A₀` the agent picks some action `a₀` (ties broken in favor of the
principal) whose payoff to the principal bounds the guarantee from above. -/
lemma exists_best_A₀ (w : S.Y → ℝ) :
    ∃ a₀ ∈ best w (↑S.A₀ : Set (Action S.Y)), S.VP w ≤ principalU w a₀ := by
  have hfin : (principalU w '' best w (↑S.A₀ : Set (Action S.Y))).Finite :=
    (S.A₀.finite_toSet.subset fun a ha => ha.1).image _
  obtain ⟨a₀, ha₀, heq⟩ :=
    ((S.admissible_A₀.best_nonempty w).image (principalU w)).csSup_mem hfin
  exact ⟨a₀, ha₀, (S.VP_le_VPA w S.admissible_A₀).trans_eq heq.symm⟩

end Setup

end CarrollProofs.C15
