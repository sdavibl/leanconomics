/-
Carroll (2015), Appendix A ("An alternative approach", argument attributed to Lucas Maestri): for
every contract `w` there is a linear contract `w'(y) = α y` whose guarantee is at least that of
`w`. This is the main step of Theorem 2.3 (numbering of the December 2012 working paper); it
avoids the separating-hyperplane argument of the main text.
-/
import CarrollProofs.Choice

open Finset

namespace CarrollProofs.C15

namespace Setup

variable (S : Setup)

/-- The linear contract with share `1` guarantees the principal `0`. -/
lemma zero_le_VP_lin_one : 0 ≤ S.VP (lin 1) :=
  S.le_VP_of_exists _ fun A hA =>
    let ⟨a, ha⟩ := hA.best_nonempty (lin 1)
    ⟨a, ha, by rw [principalU_lin]; simp⟩

/-- **Appendix A.** For every contract `w` there is a share `α ∈ [0, 1]` such that the linear
contract `α y` guarantees the principal at least as much as `w`. -/
theorem exists_linear_ge (w : S.Y → ℝ) (hw : IsContract w) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, S.VP w ≤ S.VP (lin α) := by
  by_cases hV : S.VP w ≤ 0
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hV.trans S.zero_le_VP_lin_one⟩
  rw [not_le] at hV
  -- the action `a₀ = (F₀, c₀)` chosen under the known technology `A₀`
  obtain ⟨a₀, ha₀, hle⟩ := S.exists_best_A₀ w
  have ha₀A : a₀ ∈ Actions S.Y := S.A₀_sub a₀ ha₀.1
  set y₀ := mean a₀.1 out with hy₀def
  set w₀ := mean a₀.1 w with hw₀def
  have hw₀ : 0 ≤ w₀ := mean_nonneg ha₀A.1 hw
  have hgap : S.VP w ≤ y₀ - w₀ := hle
  have hy₀ : 0 < y₀ := by linarith
  -- the share `α = E_{F₀}[w] / E_{F₀}[y]`
  set α := w₀ / y₀ with hαdef
  have hα0 : 0 ≤ α := div_nonneg hw₀ hy₀.le
  have hα1 : α < 1 := (div_lt_one hy₀).2 (by linarith)
  have hαy : α * y₀ = w₀ := div_mul_cancel₀ w₀ hy₀.ne'
  have hp₀ : principalU (lin α) a₀ = y₀ - w₀ := by
    rw [principalU_lin, sub_mul, one_mul, hαy]
  have hu₀ : agentU (lin α) a₀ = agentU w a₀ := by
    rw [agentU_lin, hαy]; rfl
  refine ⟨α, ⟨hα0, hα1.le⟩, S.le_VP_of_exists _ fun A hA => ?_⟩
  -- the action `a = (F, c)` chosen under `α y` and technology `A`
  obtain ⟨a, haA, habest⟩ := hA.best_nonempty (lin α)
  have haAct : a ∈ Actions S.Y := hA.1.2 haA
  have ha₀A' : a₀ ∈ A := hA.2 ha₀.1
  have hge : agentU w a₀ ≤ agentU (lin α) a := hu₀ ▸ habest a₀ ha₀A'
  set ya := mean a.1 out with hyadef
  have hya : 0 ≤ ya := mean_nonneg haAct.1 S.out_nonneg
  have hpa : principalU (lin α) a = (1 - α) * ya := principalU_lin α a
  by_cases h1 : y₀ ≤ ya
  · -- `E_F[y] ≥ E_{F₀}[y]`
    refine ⟨a, ⟨haA, habest⟩, ?_⟩
    rw [hpa]
    have : (1 - α) * y₀ ≤ (1 - α) * ya := mul_le_mul_of_nonneg_left h1 (by linarith)
    have e : (1 - α) * y₀ = y₀ - w₀ := by rw [sub_mul, one_mul, hαy]
    linarith
  by_cases h2 : agentU (lin α) a ≤ agentU w a₀
  · -- the agent is also willing to take `a₀`
    refine ⟨a₀, ⟨ha₀A', fun b hb => ?_⟩, by rw [hp₀]; exact hgap⟩
    rw [hu₀]
    exact (habest b hb).trans h2
  rw [not_le] at h1 h2
  -- nature adds `(F', c)` with `F' = t F₀ + (1 - t) δ₀` and `t = E_F[y] / E_{F₀}[y]`
  set t := ya / y₀ with htdef
  have ht0 : 0 ≤ t := div_nonneg hya hy₀.le
  have ht1 : t < 1 := (div_lt_one hy₀).2 h1
  have hty : t * y₀ = ya := div_mul_cancel₀ ya hy₀.ne'
  have htw : t * w₀ = α * ya := by rw [← hαy, ← hty]; ring
  set F' := t • a₀.1 + (1 - t) • (Pi.single S.y0 1 : S.Y → ℝ) with hF'def
  have hF' : F' ∈ stdSimplex ℝ S.Y := mix_mem ha₀A.1 (single_mem_stdSimplex ℝ S.y0) ht0 ht1.le
  have ha' : (F', a.2) ∈ Actions S.Y := ⟨hF', haAct.2⟩
  have hmean (g : S.Y → ℝ) : mean F' g = t * mean a₀.1 g + (1 - t) * g S.y0 := by
    rw [hF'def, mean_mix, mean_single]
  have hstrict : ∀ b ∈ S.A₀, agentU w b < agentU w (F', a.2) := by
    intro b hb
    have hb' : agentU w b ≤ agentU w a₀ := ha₀.2 b hb
    have hw0 : 0 ≤ w S.y0 := hw S.y0
    have hal : agentU (lin α) a = α * ya - a.2 := agentU_lin α a
    have : agentU w (F', a.2) = t * w₀ + (1 - t) * w S.y0 - a.2 := by
      simp only [agentU, hmean, ← hw₀def]
    have h3 : 0 ≤ (1 - t) * w S.y0 := mul_nonneg (by linarith) hw0
    linarith
  have hpa' : principalU w (F', a.2) = t * (y₀ - w₀) - (1 - t) * w S.y0 := by
    simp only [principalU, hmean, S.out_y0, ← hy₀def, ← hw₀def]; ring
  refine ⟨a, ⟨haA, habest⟩, ?_⟩
  have key := S.VP_le_of_strict w ha' hstrict
  rw [hpa'] at key
  rw [hpa]
  have h3 : 0 ≤ (1 - t) * w S.y0 := mul_nonneg (by linarith) (hw S.y0)
  have e : t * (y₀ - w₀) = (1 - α) * ya := by rw [mul_sub, hty, htw]; ring
  linarith

end Setup

end CarrollProofs.C15
