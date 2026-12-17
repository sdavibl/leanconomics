/-
Guarantees of linear contracts in Carroll (2015), Section 2.3: the lower bound (2.1), the zero
contract, and an upper bound by `M = max_{(F,c) ∈ A₀} φ(F, c)`, where `φ` is the value (2.11)
`(√E_F[y] - √c)²` when `c ≤ E_F[y]`, and `0` otherwise.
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

/-- No linear contract guarantees more than `M`. Nature adds `(δ₀, 0)` or a costless action
that the agent strictly prefers and that produces an output slightly above the agent's
guaranteed payoff divided by `α`. -/
lemma VP_lin_le_M {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : S.VP (lin α) ≤ S.M := by
  rcases hα0.eq_or_lt with rfl | hα
  · -- the zero contract: nature adds `(δ₀, 0)`
    refine S.VP_le_of_insert _ S.idle_mem fun b hb => ?_
    rcases hb.1 with hb' | hb'
    · have h := hb.2 S.idle (Or.inr rfl)
      rw [agentU_lin, agentU_lin] at h
      have hbA := S.A₀_sub b hb'
      have hc : b.2 = 0 := le_antisymm (by simp only [idle] at h; linarith) hbA.2
      have hE : 0 ≤ mean b.1 out := mean_nonneg hbA.1 S.out_nonneg
      have hphi : phi b = mean b.1 out := by
        rw [phi_of_le (by rw [hc]; exact hE), hc, Real.sqrt_zero, sub_zero, Real.sq_sqrt hE]
      rw [principalU_lin, sub_zero, one_mul, ← hphi]
      exact S.phi_le_M hb'
    · rw [Set.mem_singleton_iff.1 hb', principalU_lin, S.mean_idle_out, mul_zero]
      exact S.M_nonneg
  -- `u₀`: the agent's guaranteed payoff under `α y`, attained at `a₀ ∈ A₀`
  set u₀ := S.A₀.sup' S.A₀_nonempty (agentU (lin α)) with hu₀def
  obtain ⟨a₀, ha₀, hu₀⟩ := Finset.exists_mem_eq_sup' S.A₀_nonempty (agentU (lin α))
  rw [← hu₀def] at hu₀
  have hle : ∀ b ∈ S.A₀, agentU (lin α) b ≤ u₀ := fun b hb => Finset.le_sup' _ hb
  by_cases hneg : u₀ < 0
  · -- nature adds `(δ₀, 0)`, which the agent strictly prefers
    refine (S.VP_le_of_strict _ S.idle_mem fun b hb => ?_).trans ?_
    · have : agentU (lin α) S.idle = 0 := by rw [agentU_lin, S.mean_idle_out]; simp [idle]
      rw [this]
      exact (hle b hb).trans_lt hneg
    · rw [principalU_lin, S.mean_idle_out, mul_zero]
      exact S.M_nonneg
  rw [not_lt] at hneg
  have ha₀A := S.A₀_sub a₀ ha₀
  have hu₀' : u₀ = α * mean a₀.1 out - a₀.2 := by rw [hu₀, agentU_lin]
  have hB : (1 - α) * (mean a₀.1 out - a₀.2 / α) ≤ S.M :=
    (le_phi ha₀A.2 hα hα1 (hu₀' ▸ hneg)).trans (S.phi_le_M ha₀)
  refine le_trans ?_ hB
  have hBeq : (1 - α) * (mean a₀.1 out - a₀.2 / α) = (1 - α) * (u₀ / α) := by
    rw [hu₀']
    field_simp
  rw [hBeq]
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

end Setup

end CarrollProofs.C15
