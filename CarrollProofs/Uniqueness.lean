/-
Carroll (2015), Theorem 2.3, second part (numbering of the December 2012 working paper): under
the full-support condition, every contract that maximizes the guarantee is linear.

The paper separates the convex hull `S` of `{(w(y), y - w(y))}` from an open quadrant `T` in
`ℝ²` and reads off an affine contract `w' ≥ w`. Here the same affine bound is obtained by a
one-dimensional feasibility argument (`exists_slope`): with `u₀ = V_A(w|A₀)` and `V = V_P(w)`,
Lemma 2.1 says that any distribution with `E_F[w] > u₀` has `E_F[y - w] ≥ V`; applied to point
masses and to two-point mixtures, it yields a slope `α` with `w(y) - u₀ ≤ α (y - u₀ - V)` for
every output. The bound (2.1) for the linear contract `α y` and the optimality of `w` then force
the intercept to be `0` and, by full support, `w = α y`.
-/
import CarrollProofs.Theorem

open Finset

namespace CarrollProofs.C15

/-- One-dimensional linear feasibility: if every positive `e i` is at most `d i`, and the pairs
with `d k > 0 > d i` satisfy `d k e i ≤ d i e k`, then one slope `α ∈ [0, 1]` gives
`e i ≤ α d i` for every `i`. -/
lemma exists_slope {ι : Type*} [Fintype ι] [Nonempty ι] (e d : ι → ℝ)
    (h1 : ∀ i, 0 < e i → e i ≤ d i)
    (h2 : ∀ k i, 0 < d k → d i < 0 → d k * e i ≤ d i * e k) :
    ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ ∀ i, e i ≤ α * d i := by
  classical
  let g : ι → ℝ := fun i => if 0 < d i then max 0 (e i / d i) else 0
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hne g
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    simp only [g]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hg1 : ∀ i, g i ≤ 1 := fun i => by
    simp only [g]; split_ifs with hd
    · refine max_le zero_le_one ((div_le_one hd).2 ?_)
      rcases le_or_gt (e i) 0 with he | he
      · linarith
      · exact h1 i he
    · exact zero_le_one
  have hge : ∀ i, g i ≤ g k := fun i => hk ▸ Finset.le_sup' g (Finset.mem_univ i)
  -- a positive `e i` forces `d i > 0`
  have hpos : ∀ i, d i ≤ 0 → e i ≤ 0 := fun i hd => by
    by_contra he
    rw [not_le] at he
    linarith [h1 i he]
  refine ⟨g k, hg0 k, hg1 k, fun i => ?_⟩
  rcases lt_trichotomy (d i) 0 with hd | hd | hd
  · -- `d i < 0`
    have hei := hpos i hd.le
    by_cases hgk : g k = 0
    · rw [hgk, zero_mul]; exact hei
    · have hdk : 0 < d k := by
        by_contra hdk
        exact hgk (by simp only [g, if_neg hdk])
      have hgk' : g k = e k / d k := by
        have hmax : g k = max 0 (e k / d k) := by simp only [g, if_pos hdk]
        rw [hmax] at hgk ⊢
        rcases le_total (e k / d k) 0 with h | h
        · exact absurd (max_eq_left h) hgk
        · exact max_eq_right h
      rw [hgk', div_mul_eq_mul_div, le_div_iff₀ hdk]
      linarith [h2 k i hdk hd]
  · rw [hd, mul_zero]; exact hpos i hd.le
  · -- `d i > 0`
    have hgi : e i / d i ≤ g i := by
      simp only [g, if_pos hd]; exact le_max_right _ _
    exact (div_le_iff₀ hd).1 (hgi.trans (hge i))

/-- The two-point inequality: mixing an output above the line with one below it. -/
lemma two_point {dk di ek ei t : ℝ} (hk : 0 < dk) (hi : di < 0) (ht : t * (dk - di) = -di)
    (hK : 0 < t * ek + (1 - t) * ei → t * ek + (1 - t) * ei ≤ t * dk + (1 - t) * di) :
    dk * ei ≤ di * ek := by
  have hs : 0 < dk - di := by linarith
  have h1 : (1 - t) * (dk - di) = dk := by linear_combination (-1 : ℝ) * ht
  have hd0 : t * dk + (1 - t) * di = 0 := by
    have h : (t * dk + (1 - t) * di) * (dk - di) = 0 := by
      linear_combination dk * ht + di * h1
    exact (mul_eq_zero.1 h).resolve_right hs.ne'
  have hem : (t * ek + (1 - t) * ei) * (dk - di) = -di * ek + dk * ei := by
    linear_combination ek * ht + ei * h1
  have hle : t * ek + (1 - t) * ei ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    linarith [hK hc]
  nlinarith

/-- The final step: the bound (2.1) for `α y` and the optimality of `w` force the intercept `β`
and the slack `D` to vanish. -/
lemma intercept_eq_zero {α V u₀ E₀ c₀ q mw β D : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hq : c₀ = α * q) (hlow : (1 - α) * (E₀ - q) ≤ V) (hu : u₀ = mw - c₀)
    (hβ : β = u₀ - α * (u₀ + V)) (hD : D = α * E₀ + β - mw) (hD0 : 0 ≤ D) (hβ0 : 0 ≤ β) :
    D = 0 ∧ β = 0 := by
  have key : (1 - α) * D + α * β = -(α * (V - (1 - α) * (E₀ - q))) := by
    subst hq hu hβ hD; ring
  have h3 : 0 ≤ α * (V - (1 - α) * (E₀ - q)) := mul_nonneg hα.le (by linarith)
  have h4 : 0 ≤ (1 - α) * D := mul_nonneg (by linarith) hD0
  have h5 : 0 ≤ α * β := mul_nonneg hα.le hβ0
  have h6 : (1 - α) * D = 0 := by linarith
  have h7 : α * β = 0 := by linarith
  exact ⟨(mul_eq_zero.1 h6).resolve_left (by linarith),
    (mul_eq_zero.1 h7).resolve_left hα.ne'⟩

namespace Setup

variable (S : Setup)

/-- The full-support condition (Section 2.2): every known action other than `(δ₀, 0)` puts
positive probability on every output. -/
def FullSupport : Prop := ∀ a ∈ S.A₀, a ≠ S.idle → ∀ i, 0 < a.1 i

/-- Lemma 2.1, the inequality used in the separation: if the agent's payoff `u₀` under `A₀` is
strictly exceeded by `E_F[w]`, then `F` gives the principal at least the guarantee. -/
lemma VP_le_of_mean_gt (w : S.Y → ℝ) {u₀ : ℝ} (hu : ∀ b ∈ S.A₀, agentU w b ≤ u₀)
    {F : S.Y → ℝ} (hF : F ∈ stdSimplex ℝ S.Y) (h : u₀ < mean F w) :
    S.VP w ≤ mean F out - mean F w :=
  S.VP_le_of_strict w (a := (F, 0)) ⟨hF, le_rfl⟩ fun b hb => by
    show agentU w b < mean F w - 0
    linarith [hu b hb]

lemma mean_idle (g : S.Y → ℝ) : mean S.idle.1 g = g S.y0 :=
  mean_single S.y0 g

/-- **Theorem 2.3 (second part).** Under nontriviality and the full-support condition, every
contract that maximizes the guarantee is linear. -/
theorem optimal_is_linear (hnt : S.Nontrivial) (hfs : S.FullSupport) (w : S.Y → ℝ)
    (hw : IsContract w) (hopt : ∀ w' : S.Y → ℝ, IsContract w' → S.VP w' ≤ S.VP w) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, w = lin α := by
  -- the guarantee of `w` is positive
  obtain ⟨α₁, hα₁, hpos, -⟩ := S.optimal_guarantee_pos hnt
  have hV : 0 < S.VP w := hpos.trans_le (hopt _ (isContract_lin hα₁.1 S))
  -- the action `a₀` chosen under `A₀`, and the agent's payoff `u₀` there
  obtain ⟨a₀, ha₀, hle⟩ := S.exists_best_A₀ w
  have ha₀A := S.A₀_sub a₀ ha₀.1
  obtain ⟨u₀, hu₀def⟩ : ∃ u, u = agentU w a₀ := ⟨_, rfl⟩
  have hu₀w : u₀ = mean a₀.1 w - a₀.2 := hu₀def
  have hu : ∀ b ∈ S.A₀, agentU w b ≤ u₀ := fun b hb => hu₀def ▸ ha₀.2 b hb
  have hlep : S.VP w ≤ mean a₀.1 out - mean a₀.1 w := hle
  by_cases hA : ∀ i, w i ≤ u₀
  · -- `w ≤ u₀` everywhere: either `w = 0`, or the zero contract does strictly better
    have hmw : mean a₀.1 w ≤ u₀ := mean_le ha₀A.1 hA
    have hc₀ : a₀.2 = 0 := le_antisymm (by linarith) ha₀A.2
    rcases ((hw S.y0).trans (hA S.y0)).eq_or_lt with hu0 | hu0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, funext fun i => ?_⟩
      have h1 := hA i
      have h2 := hw i
      simp only [lin, zero_mul]
      linarith
    · exfalso
      have h2 := S.le_VP_lin_zero ha₀.1 hc₀
      have h3 := hopt (lin 0) (isContract_lin le_rfl S)
      linarith
  rw [not_forall] at hA
  obtain ⟨j, hj⟩ := hA
  rw [not_le] at hj
  -- `a₀` is not `(δ₀, 0)`, so it has full support
  have hne : a₀ ≠ S.idle := by
    intro h
    rw [h, S.mean_idle_out, S.mean_idle] at hlep
    linarith [hw S.y0]
  have hfull := hfs a₀ ha₀.1 hne
  -- Lemma 2.1 at point masses and two-point mixtures
  have hK1 : ∀ i, 0 < w i - u₀ → w i - u₀ ≤ out i - u₀ - S.VP w := by
    intro i hi
    have h := S.VP_le_of_mean_gt w hu (single_mem_stdSimplex ℝ i)
      (by rw [mean_single]; linarith)
    rw [mean_single, mean_single] at h
    linarith
  have hK2 : ∀ k i, 0 < out k - u₀ - S.VP w → out i - u₀ - S.VP w < 0 →
      (out k - u₀ - S.VP w) * (w i - u₀) ≤ (out i - u₀ - S.VP w) * (w k - u₀) := by
    intro k i hk hi
    have hs : 0 < (out k - u₀ - S.VP w) - (out i - u₀ - S.VP w) := by linarith
    obtain ⟨t, htdef⟩ : ∃ t, t = -(out i - u₀ - S.VP w) /
        ((out k - u₀ - S.VP w) - (out i - u₀ - S.VP w)) := ⟨_, rfl⟩
    have ht : t * ((out k - u₀ - S.VP w) - (out i - u₀ - S.VP w)) = -(out i - u₀ - S.VP w) := by
      rw [htdef]; exact div_mul_cancel₀ _ hs.ne'
    have ht0 : 0 ≤ t := by rw [htdef]; exact div_nonneg (by linarith) hs.le
    have ht1 : t ≤ 1 := by rw [htdef]; exact (div_le_one hs).2 (by linarith)
    have hF := mix_mem (single_mem_stdSimplex ℝ k) (single_mem_stdSimplex ℝ i) ht0 ht1
    have hmean (g : S.Y → ℝ) :
        mean (t • (Pi.single k 1 : S.Y → ℝ) + (1 - t) • Pi.single i 1) g =
          t * g k + (1 - t) * g i := by
      rw [mean_mix, mean_single, mean_single]
    refine two_point hk hi ht fun hpos => ?_
    have h := S.VP_le_of_mean_gt w hu hF (by rw [hmean]; linarith)
    rw [hmean, hmean] at h
    linarith
  -- the slope `α` and the intercept `β` of the affine bound `w ≤ α y + β`
  haveI : Nonempty S.Y := ⟨S.y0⟩
  obtain ⟨α, hα0, hα1, hαe⟩ := exists_slope (fun i => w i - u₀)
    (fun i => out i - u₀ - S.VP w) hK1 hK2
  have hαe' : ∀ i, w i - u₀ ≤ α * (out i - u₀ - S.VP w) := hαe
  have hαpos : 0 < α := by
    rcases hα0.eq_or_lt with h | h
    · have := hαe' j
      rw [← h, zero_mul] at this
      linarith
    · exact h
  obtain ⟨β, hβ⟩ : ∃ β, β = u₀ - α * (u₀ + S.VP w) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by
    have := hαe' S.y0
    rw [S.out_y0] at this
    linarith [hw S.y0]
  have hα1' : α < 1 := lt_of_le_of_ne hα1 fun h => by
    rw [h] at hβ
    linarith
  have hw' : ∀ i, w i ≤ α * out i + β := fun i => by linarith [hαe' i]
  -- the slack `D = E_{F₀}[α y + β - w] ≥ 0`
  obtain ⟨D, hDdef⟩ : ∃ D, D = ∑ i, a₀.1 i * (α * out i + β - w i) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hDdef]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ha₀A.1.1 i) (by linarith [hw' i])
  have hDeq : D = α * mean a₀.1 out + β - mean a₀.1 w := by
    have e : ∀ i, a₀.1 i * (α * out i + β - w i) =
        α * (a₀.1 i * out i) + a₀.1 i * β - a₀.1 i * w i := fun i => by ring
    rw [hDdef, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ha₀A.1.2, one_mul]
    rfl
  -- (2.1) for `α y`, and the optimality of `w`
  have hlow := (S.le_VP_lin hαpos hα1 ha₀.1).trans (hopt (lin α) (isContract_lin hα0 S))
  obtain ⟨hDz, hβz⟩ := intercept_eq_zero hαpos hα1' (mul_div_cancel₀ a₀.2 hαpos.ne').symm
    hlow hu₀w hβ hDeq hD0 hβ0
  -- full support: `D = 0` forces `w = α y + β = α y`
  refine ⟨α, ⟨hα0, hα1⟩, funext fun i => ?_⟩
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (ha₀A.1.1 i) (by linarith [hw' i])).1 (hDdef ▸ hDz) i (Finset.mem_univ i)
  have hzero : α * out i + β - w i = 0 :=
    (mul_eq_zero.1 hterms).resolve_left (hfull i).ne'
  show w i = α * out i
  linarith

end Setup

end CarrollProofs.C15
