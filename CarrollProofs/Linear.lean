/-
Guarantees of linear contracts in Carroll (2015), Section 2.3: the lower bound (2.1), the exact
formula (2.3) of Lemma 2.2 (also at `α = 0`), and the upper bound by
`M = max_{(F,c) ∈ A₀} φ(F, c)`, where `φ` is the value (2.11) `(√E_F[y] - √c)²` when
`c ≤ E_F[y]`, and `0` otherwise.
-/
import CarrollProofs.Compare

open Finset

namespace CarrollProofs.C15

variable {Y : Finset ℝ}

/-- The value (2.11) of the best linear contract for the known action `(F, c)`. -/
noncomputable def phi (a : Action Y) : ℝ :=
  if a.2 ≤ mean a.1 out then (√(mean a.1 out) - √a.2) ^ 2 else 0

lemma phi_nonneg (a : Action Y) : 0 ≤ phi a := by
  unfold phi; split_ifs <;> positivity

lemma phi_of_le {a : Action Y} (h : a.2 ≤ mean a.1 out) :
    phi a = (√(mean a.1 out) - √a.2) ^ 2 :=
  if_pos h

/-- `(1 - α)(s² - t²/α) ≤ (s - t)²`, a form of the AM-GM inequality. -/
lemma amgm {s t α : ℝ} (hα : 0 < α) : (1 - α) * (s ^ 2 - t ^ 2 / α) ≤ (s - t) ^ 2 := by
  have hα' := hα.ne'
  have e : (1 - α) * (s ^ 2 - t ^ 2 / α) = (s - t) ^ 2 - (α * s - t) ^ 2 / α := by
    field_simp
    ring
  rw [e]
  have := div_nonneg (sq_nonneg (α * s - t)) hα.le
  linarith

/-- The lower bound (2.1) for one known action never exceeds `φ`. -/
lemma le_phi {a : Action Y} (hc : 0 ≤ a.2) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hu : 0 ≤ α * mean a.1 out - a.2) : (1 - α) * (mean a.1 out - a.2 / α) ≤ phi a := by
  have hE : 0 ≤ mean a.1 out := by nlinarith
  have hcE : a.2 ≤ mean a.1 out := by nlinarith
  rw [phi_of_le hcE]
  calc (1 - α) * (mean a.1 out - a.2 / α)
      = (1 - α) * (√(mean a.1 out) ^ 2 - √a.2 ^ 2 / α) := by
        rw [Real.sq_sqrt hE, Real.sq_sqrt hc]
    _ ≤ _ := amgm hα

/-- The share `√c / √E` attains `φ` in (2.1). -/
lemma sq_sub_eq {E c : ℝ} (hc : 0 < c) (hcE : c ≤ E) :
    (√E - √c) ^ 2 = (1 - √c / √E) * (E - c / (√c / √E)) := by
  have hE : 0 < E := hc.trans_le hcE
  have hs := Real.sq_sqrt hE.le
  have ht := Real.sq_sqrt hc.le
  have hs0 := (Real.sqrt_pos.2 hE).ne'
  have ht0 := (Real.sqrt_pos.2 hc).ne'
  generalize √E = s at *
  generalize √c = t at *
  subst hs ht
  field_simp

namespace Setup

variable (S : Setup)

/-- `M = max_{(F,c) ∈ A₀} φ(F, c)`: the best value of a linear contract (2.11). -/
noncomputable def M : ℝ := S.A₀.sup' S.A₀_nonempty phi

lemma phi_le_M {a : Action S.Y} (ha : a ∈ S.A₀) : phi a ≤ S.M :=
  Finset.le_sup' phi ha

lemma M_nonneg : 0 ≤ S.M :=
  let ⟨a, ha⟩ := S.A₀_nonempty
  (phi_nonneg a).trans (S.phi_le_M ha)

/-- The action `(δ₀, 0)`: output `0` at no cost. -/
noncomputable def idle : Action S.Y := ((Pi.single S.y0 1 : S.Y → ℝ), 0)

lemma idle_mem : S.idle ∈ Actions S.Y := ⟨single_mem_stdSimplex ℝ S.y0, le_rfl⟩

lemma mean_idle_out : mean S.idle.1 out = 0 := by
  rw [idle, mean_single, S.out_y0]

/-- **(2.1).** A linear contract with share `α ∈ (0, 1]` guarantees
`(1 - α)(E_F[y] - c/α)` for every known action `(F, c)`. -/
lemma le_VP_lin {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {a₀ : Action S.Y} (ha₀ : a₀ ∈ S.A₀) :
    (1 - α) * (mean a₀.1 out - a₀.2 / α) ≤ S.VP (lin α) :=
  S.le_VP_of_exists _ fun A hA => by
    obtain ⟨a, haA, habest⟩ := hA.best_nonempty (lin α)
    refine ⟨a, ⟨haA, habest⟩, ?_⟩
    have h := habest a₀ (hA.2 ha₀)
    rw [agentU_lin, agentU_lin] at h
    have hc : 0 ≤ a.2 := (hA.1.2 haA).2
    rw [principalU_lin]
    have h3 : mean a₀.1 out - mean a.1 out ≤ a₀.2 / α := (le_div_iff₀ hα).2 (by nlinarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The zero contract guarantees `E_F[y]` for every known costless action `(F, 0)`. -/
lemma le_VP_lin_zero {a₀ : Action S.Y} (ha₀ : a₀ ∈ S.A₀) (hc : a₀.2 = 0) :
    mean a₀.1 out ≤ S.VP (lin 0) :=
  S.le_VP_of_exists _ fun A hA => by
    refine ⟨a₀, ⟨hA.2 ha₀, fun b hb => ?_⟩, by rw [principalU_lin]; simp⟩
    have hb : 0 ≤ b.2 := (hA.1.2 hb).2
    rw [agentU_lin, agentU_lin, hc]
    linarith

/-- A linear contract with share at most `1` guarantees a nonnegative payoff. -/
lemma VP_lin_nonneg {α : ℝ} (hα1 : α ≤ 1) : 0 ≤ S.VP (lin α) :=
  S.le_VP_of_exists _ fun A hA => by
    obtain ⟨a, haA, habest⟩ := hA.best_nonempty (lin α)
    refine ⟨a, ⟨haA, habest⟩, ?_⟩
    rw [principalU_lin]
    exact mul_nonneg (by linarith) (mean_nonneg (hA.1.2 haA).1 S.out_nonneg)

/-- **(2.3) at `α = 0`, upper half.** The zero contract guarantees at most any `x ≥ 0` that
bounds `E_F[y]` over the known costless actions: nature adds `(δ₀, 0)`. -/
lemma VP_lin_zero_le {x : ℝ} (hx0 : 0 ≤ x) (h : ∀ a ∈ S.A₀, a.2 = 0 → mean a.1 out ≤ x) :
    S.VP (lin 0) ≤ x := by
  refine S.VP_le_of_insert _ S.idle_mem fun b hb => ?_
  rcases hb.1 with hb' | hb'
  · have h' := hb.2 S.idle (Or.inr rfl)
    rw [agentU_lin, agentU_lin] at h'
    have hbA := S.A₀_sub b hb'
    have hc : b.2 = 0 := le_antisymm (by simp only [idle] at h'; linarith) hbA.2
    rw [principalU_lin, sub_zero, one_mul]
    exact h b hb' hc
  · rw [Set.mem_singleton_iff.1 hb', principalU_lin, S.mean_idle_out, mul_zero]
    exact hx0

/-- `V_A(w|A₀)`: the payoff the agent can guarantee himself with the known actions. -/
noncomputable def VA₀ (w : S.Y → ℝ) : ℝ := S.A₀.sup' S.A₀_nonempty (agentU w)

lemma agentU_le_VA₀ (w : S.Y → ℝ) {b : Action S.Y} (hb : b ∈ S.A₀) : agentU w b ≤ S.VA₀ w :=
  Finset.le_sup' _ hb

lemma exists_VA₀_eq (w : S.Y → ℝ) : ∃ a₀ ∈ S.A₀, S.VA₀ w = agentU w a₀ :=
  Finset.exists_mem_eq_sup' S.A₀_nonempty (agentU w)

/-- If `a₀` attains `V_A(α y|A₀)`, then `(1 - α) V_A / α = (1 - α)(E_{F₀}[y] - c₀/α)`. -/
lemma one_sub_mul_div_eq {α : ℝ} (hα : 0 < α) {a₀ : Action S.Y} (_ha₀ : a₀ ∈ S.A₀)
    (hu₀ : S.VA₀ (lin α) = agentU (lin α) a₀) :
    (1 - α) * (mean a₀.1 out - a₀.2 / α) = (1 - α) * (S.VA₀ (lin α) / α) := by
  rw [hu₀, agentU_lin]
  field_simp

/-- **(2.3), upper half.** For `α ∈ (0, 1]`,
`V_P(α y) ≤ max(0, (1 - α) V_A(α y|A₀) / α)`. Nature adds `(δ₀, 0)` if the agent's known payoff
is negative, and otherwise a costless action that the agent strictly prefers and whose mean
output is slightly above `V_A / α`. -/
lemma VP_lin_le_formula {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    S.VP (lin α) ≤ max 0 ((1 - α) * (S.VA₀ (lin α) / α)) := by
  set u₀ := S.VA₀ (lin α) with hu₀def
  have hle : ∀ b ∈ S.A₀, agentU (lin α) b ≤ u₀ := fun b hb => S.agentU_le_VA₀ _ hb
  by_cases hneg : u₀ < 0
  · -- nature adds `(δ₀, 0)`, which the agent strictly prefers
    refine (S.VP_le_of_strict _ S.idle_mem fun b hb => ?_).trans ?_
    · have : agentU (lin α) S.idle = 0 := by rw [agentU_lin, S.mean_idle_out]; simp [idle]
      rw [this]
      exact (hle b hb).trans_lt hneg
    · rw [principalU_lin, S.mean_idle_out, mul_zero]
      exact le_max_left _ _
  rw [not_lt] at hneg
  refine le_trans ?_ (le_max_right _ _)
  by_cases htop : α * S.ymax ≤ u₀
  · -- every output is at most `u₀ / α`: the known technology already bounds the guarantee
    refine (S.VP_le_VPA _ S.admissible_A₀).trans
      (VPA_le (S.admissible_A₀.best_nonempty _) fun b hb => ?_)
    rw [principalU_lin]
    have h1 : mean b.1 out ≤ S.ymax := mean_le (S.A₀_sub b hb.1).1 S.out_le_ymax
    have h2 : S.ymax ≤ u₀ / α := (le_div_iff₀ hα).2 (by linarith)
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
  rw [not_le] at htop
  have hymax : 0 < S.ymax := by nlinarith
  have hq : u₀ / α < S.ymax := (div_lt_iff₀ hα).2 (by linarith)
  have hu₀α : 0 ≤ u₀ / α := div_nonneg hneg hα.le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- nature adds `(F, 0)` with `E_F[y] = m`, slightly above `u₀ / α`
  set m := min (u₀ / α + ε) S.ymax with hmdef
  have hm1 : u₀ / α < m := lt_min (by linarith) hq
  have hm2 : m ≤ S.ymax := min_le_right _ _
  have hm3 : m ≤ u₀ / α + ε := min_le_left _ _
  set q := m / S.ymax with hqdef
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hymax.le
  have hq1 : q ≤ 1 := (div_le_one hymax).2 hm2
  have hqm : q * S.ymax = m := div_mul_cancel₀ m hymax.ne'
  set F := q • (Pi.single S.yTop 1 : S.Y → ℝ) + (1 - q) • (Pi.single S.y0 1 : S.Y → ℝ)
    with hFdef
  have hF : F ∈ stdSimplex ℝ S.Y :=
    mix_mem (single_mem_stdSimplex ℝ S.yTop) (single_mem_stdSimplex ℝ S.y0) hq0 hq1
  have hFm : mean F out = m := by
    rw [hFdef, mean_mix, mean_single, mean_single, S.out_yTop, S.out_y0, mul_zero, add_zero, hqm]
  have hz : (F, (0 : ℝ)) ∈ Actions S.Y := ⟨hF, le_rfl⟩
  have hagent : agentU (lin α) (F, (0 : ℝ)) = α * m := by
    rw [agentU_lin]
    show α * mean F out - 0 = α * m
    rw [hFm, sub_zero]
  have hprin : principalU (lin α) (F, (0 : ℝ)) = (1 - α) * m := by
    rw [principalU_lin]
    exact congrArg (fun x => (1 - α) * x) hFm
  have hαu : α * (u₀ / α) = u₀ := mul_div_cancel₀ u₀ hα.ne'
  have key := S.VP_le_of_strict _ hz fun b hb => by
    rw [hagent]
    have := mul_lt_mul_of_pos_left hm1 hα
    linarith [hle b hb]
  rw [hprin] at key
  have h4 := mul_le_mul_of_nonneg_left hm3 (by linarith : (0 : ℝ) ≤ 1 - α)
  nlinarith

/-- No linear contract with share in `[0, 1]` guarantees more than `M`. -/
lemma VP_lin_le_M {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : S.VP (lin α) ≤ S.M := by
  rcases hα0.eq_or_lt with rfl | hα
  · refine S.VP_lin_zero_le S.M_nonneg fun b hb hc => ?_
    have hE : 0 ≤ mean b.1 out := mean_nonneg (S.A₀_sub b hb).1 S.out_nonneg
    have hphi : phi b = mean b.1 out := by
      rw [phi_of_le (by rw [hc]; exact hE), hc, Real.sqrt_zero, sub_zero, Real.sq_sqrt hE]
    rw [← hphi]
    exact S.phi_le_M hb
  refine (S.VP_lin_le_formula hα hα1).trans (max_le S.M_nonneg ?_)
  obtain ⟨a₀, ha₀, hu₀⟩ := S.exists_VA₀_eq (lin α)
  by_cases hneg : S.VA₀ (lin α) < 0
  · have h1 : S.VA₀ (lin α) / α < 0 := div_neg_of_neg_of_pos hneg hα
    nlinarith [S.M_nonneg]
  rw [not_lt] at hneg
  have ha₀A := S.A₀_sub a₀ ha₀
  have hu₀' : S.VA₀ (lin α) = α * mean a₀.1 out - a₀.2 := by rw [hu₀, agentU_lin]
  rw [← S.one_sub_mul_div_eq hα ha₀ hu₀]
  exact (le_phi ha₀A.2 hα hα1 (hu₀' ▸ hneg)).trans (S.phi_le_M ha₀)

/-- **(2.3), exact.** For `α ∈ (0, 1]` the linear contract `α y` guarantees exactly
`max(0, (1 - α) V_A(α y|A₀) / α)`. -/
theorem VP_lin_eq {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    S.VP (lin α) = max 0 ((1 - α) * (S.VA₀ (lin α) / α)) := by
  refine le_antisymm (S.VP_lin_le_formula hα hα1) (max_le (S.VP_lin_nonneg hα1) ?_)
  obtain ⟨a₀, ha₀, hu₀⟩ := S.exists_VA₀_eq (lin α)
  rw [← S.one_sub_mul_div_eq hα ha₀ hu₀]
  exact S.le_VP_lin hα hα1 ha₀

/-- The second form of (2.1): `(1 - α) V_A(α y|A₀) / α = max_{(F,c) ∈ A₀} (1 - α)(E_F[y] - c/α)`. -/
lemma one_sub_mul_VA₀_div_eq {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (1 - α) * (S.VA₀ (lin α) / α) =
      S.A₀.sup' S.A₀_nonempty fun a => (1 - α) * (mean a.1 out - a.2 / α) := by
  obtain ⟨a₀, ha₀, hu₀⟩ := S.exists_VA₀_eq (lin α)
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun b hb => ?_)
  · rw [← S.one_sub_mul_div_eq hα ha₀ hu₀]
    exact Finset.le_sup' (fun a => (1 - α) * (mean a.1 out - a.2 / α)) ha₀
  · have e : mean b.1 out - b.2 / α = agentU (lin α) b / α := by
      rw [agentU_lin]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (S.agentU_le_VA₀ _ hb) hα.le) (by linarith)

/-- A linear contract with share `α ≥ 1` guarantees at most `0`. -/
lemma VP_lin_nonpos {α : ℝ} (hα1 : 1 ≤ α) : S.VP (lin α) ≤ 0 :=
  (S.VP_le_VPA _ S.admissible_A₀).trans
    (VPA_le (S.admissible_A₀.best_nonempty _) fun b hb => by
      rw [principalU_lin]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (mean_nonneg (S.A₀_sub b hb.1).1 S.out_nonneg))

/-- **Lemma 2.2.** If the linear contract `α y` (`α > 0`) has a positive guarantee, then
`V_P(α y) = max_{(F,c) ∈ A₀} ((1 - α) E_F[y] - (1 - α) c / α)`. The paper also assumes
`V_P(α y) ≥ V_P(0)`; it is not needed. -/
theorem lemma_2_2 {α : ℝ} (hα : 0 < α) (hpos : 0 < S.VP (lin α)) :
    S.VP (lin α) =
      S.A₀.sup' S.A₀_nonempty fun a => (1 - α) * mean a.1 out - (1 - α) / α * a.2 := by
  have hα1 : α ≤ 1 := by
    by_contra h
    rw [not_le] at h
    linarith [S.VP_lin_nonpos h.le]
  have e : (fun a : Action S.Y => (1 - α) * mean a.1 out - (1 - α) / α * a.2) =
      fun a => (1 - α) * (mean a.1 out - a.2 / α) := by
    funext a; ring
  rw [e, ← S.one_sub_mul_VA₀_div_eq hα hα1]
  have h := S.VP_lin_eq hα hα1
  rw [h] at hpos ⊢
  exact max_eq_right (le_of_lt (by
    by_contra hc
    rw [not_lt] at hc
    rw [max_eq_left hc] at hpos
    exact lt_irrefl _ hpos))

/-- **Lemma 2.2 at `α = 0`.** The zero contract guarantees the largest `E_F[y]` over the known
costless actions `(F, 0)`, and `0` if there is none (`sSup ∅ = 0`). -/
theorem VP_lin_zero_eq :
    S.VP (lin 0) = sSup ((fun a : Action S.Y => mean a.1 out) '' {a | a ∈ S.A₀ ∧ a.2 = 0}) := by
  set T := (fun a : Action S.Y => mean a.1 out) '' {a | a ∈ S.A₀ ∧ a.2 = 0} with hTdef
  have hfin : T.Finite := (S.A₀.finite_toSet.subset fun a ha => ha.1).image _
  rcases T.eq_empty_or_nonempty with hT | hT
  · rw [hT, Real.sSup_empty]
    refine le_antisymm (S.VP_lin_zero_le le_rfl fun a ha hc => ?_) (S.VP_lin_nonneg zero_le_one)
    have hmem : mean a.1 out ∈ T := ⟨a, ⟨ha, hc⟩, rfl⟩
    rw [hT] at hmem
    exact absurd hmem (Set.notMem_empty _)
  have hbdd : BddAbove T := hfin.bddAbove
  refine le_antisymm (S.VP_lin_zero_le ?_ fun a ha hc => le_csSup hbdd ⟨a, ⟨ha, hc⟩, rfl⟩) ?_
  · obtain ⟨_, ⟨a, ⟨ha, hc⟩, rfl⟩⟩ := hT
    exact (mean_nonneg (S.A₀_sub a ha).1 S.out_nonneg).trans
      (le_csSup hbdd ⟨a, ⟨ha, hc⟩, rfl⟩)
  · obtain ⟨a, ⟨ha, hc⟩, heq⟩ := hT.csSup_mem hfin
    rw [← heq]
    exact S.le_VP_lin_zero ha hc

end Setup

end CarrollProofs.C15
