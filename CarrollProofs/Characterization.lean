/-
Carroll (2015), Lemma 2.1 (numbering of the December 2012 working paper): for a nonzero contract
`w` that does at least as well as the zero contract,

  `V_P(w) = min { E_F[y - w(y)] : F ∈ Δ(Y), E_F[w(y)] ≥ V_A(w|A₀) }`,   (2.2)

and, if `V_P(w) > 0`, every minimizer satisfies `E_F[w(y)] = V_A(w|A₀)`.

The proof follows the paper. The guarantee is at least the minimum because the agent's choice in
any technology pays him at least `V_A(w|A₀)`. It is at most the minimum because nature can add
`(F', 0)` with `F'` a mixture of the minimizer and a point mass on an output that pays more than
`V_A(w|A₀)`; such an output exists, since otherwise the zero contract would do strictly better.
The `ε → 0` limit is handled by `le_of_forall_mix`.
-/
import CarrollProofs.Uniqueness

open Finset

namespace CarrollProofs.C15

/-- For `a > 0`, some `ε ∈ (0, 1]` has `ε b ≤ a`. -/
lemma exists_small {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ε * b ≤ a := by
  have hd : 0 < |b| + a := by positivity
  refine ⟨a / (|b| + a), div_pos ha hd, (div_le_one hd).2 (by linarith [abs_nonneg b]), ?_⟩
  have h1 : a / (|b| + a) * b ≤ a / (|b| + a) * |b| :=
    mul_le_mul_of_nonneg_left (le_abs_self b) (div_pos ha hd).le
  have h2 : a / (|b| + a) * |b| ≤ a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith [abs_nonneg b]
  linarith

/-- The `ε → 0` step: if `V ≤ X + ε (Z - X)` for every `ε ∈ (0, 1]`, then `V ≤ X`. -/
lemma le_of_forall_mix {V X Z : ℝ} (h : ∀ ε, 0 < ε → ε ≤ 1 → V ≤ X + ε * (Z - X)) : V ≤ X := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨ε, hε, hε1, hεb⟩ := exists_small (half_pos (sub_pos.2 hc)) (Z - X)
  linarith [h ε hε hε1]

namespace Setup

variable (S : Setup)

lemma continuous_mean (g : S.Y → ℝ) : Continuous fun F : S.Y → ℝ => mean F g := by
  unfold mean
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

/-- The constraint set of (2.2): distributions that pay the agent at least `V_A(w|A₀)`. -/
def lemma21Set (w : S.Y → ℝ) : Set (S.Y → ℝ) :=
  {F | F ∈ stdSimplex ℝ S.Y ∧ S.VA₀ w ≤ mean F w}

/-- (2.2), lower half: the guarantee is at least the infimum in (2.2). -/
lemma le_VP_of_lemma21Set (w : S.Y → ℝ) {x : ℝ}
    (h : ∀ F ∈ S.lemma21Set w, x ≤ mean F out - mean F w) : x ≤ S.VP w :=
  S.le_VP_of_exists _ fun A hA => by
    obtain ⟨a, haA, habest⟩ := hA.best_nonempty w
    refine ⟨a, ⟨haA, habest⟩, h a.1 ⟨(hA.1.2 haA).1, ?_⟩⟩
    obtain ⟨a₀, ha₀, hu₀⟩ := S.exists_VA₀_eq w
    have h1 : agentU w a₀ ≤ agentU w a := habest a₀ (hA.2 ha₀)
    have hc : 0 ≤ a.2 := (hA.1.2 haA).2
    rw [hu₀]
    simp only [agentU] at h1 ⊢
    linarith

/-- Under the hypotheses of Lemma 2.1, some output pays strictly more than `V_A(w|A₀)`:
otherwise the zero contract would guarantee strictly more than `w`. -/
lemma exists_gt_VA₀ (w : S.Y → ℝ) (hw : IsContract w) (hw0 : w ≠ 0)
    (hV0 : S.VP (lin 0) ≤ S.VP w) : ∃ j, S.VA₀ w < w j := by
  by_contra hcon
  have hA : ∀ j, w j ≤ S.VA₀ w := fun j => by
    by_contra h
    exact hcon ⟨j, lt_of_not_ge h⟩
  obtain ⟨a₀, ha₀, hle⟩ := S.exists_best_A₀ w
  have ha₀A := S.A₀_sub a₀ ha₀.1
  have hu₀ : S.VA₀ w = agentU w a₀ :=
    le_antisymm (Finset.sup'_le _ _ fun b hb => ha₀.2 b hb) (S.agentU_le_VA₀ w ha₀.1)
  have hu₀w : S.VA₀ w = mean a₀.1 w - a₀.2 := hu₀
  have hmw : mean a₀.1 w ≤ S.VA₀ w := mean_le ha₀A.1 hA
  have hc₀ : a₀.2 = 0 := le_antisymm (by linarith) ha₀A.2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
  have hlep : S.VP w ≤ mean a₀.1 out - mean a₀.1 w := hle
  have h2 := S.le_VP_lin_zero ha₀.1 hc₀
  linarith [hA i]

/-- (2.2), upper half: under the hypotheses of Lemma 2.1, every distribution in the constraint
set gives the principal at least the guarantee. -/
lemma VP_le_of_lemma21Set (w : S.Y → ℝ) (hw : IsContract w) (hw0 : w ≠ 0)
    (hV0 : S.VP (lin 0) ≤ S.VP w) {F : S.Y → ℝ} (hF : F ∈ S.lemma21Set w) :
    S.VP w ≤ mean F out - mean F w := by
  have hu : ∀ b ∈ S.A₀, agentU w b ≤ S.VA₀ w := fun b hb => S.agentU_le_VA₀ w hb
  rcases hF.2.lt_or_eq with hlt | heq
  · exact S.VP_le_of_mean_gt w hu hF.1 hlt
  -- `E_F[w] = V_A(w|A₀)`: mix `F` with a point mass on an output paying more
  obtain ⟨j, hj⟩ := S.exists_gt_VA₀ w hw hw0 hV0
  refine le_of_forall_mix (Z := out j - w j) fun ε hε hε1 => ?_
  have hG := mix_mem (single_mem_stdSimplex ℝ j) hF.1 hε.le hε1
  have hmean (g : S.Y → ℝ) :
      mean (ε • (Pi.single j 1 : S.Y → ℝ) + (1 - ε) • F) g = ε * g j + (1 - ε) * mean F g := by
    rw [mean_mix, mean_single]
  have h := S.VP_le_of_mean_gt w hu hG (by rw [hmean, ← heq]; nlinarith)
  rw [hmean, hmean] at h
  linarith

/-- **Lemma 2.1, (2.2).** For a nonzero contract `w` with `V_P(w) ≥ V_P(0)`, the guarantee is
the minimum of `E_F[y - w(y)]` over `F ∈ Δ(Y)` with `E_F[w(y)] ≥ V_A(w|A₀)`. -/
theorem lemma_2_1 (w : S.Y → ℝ) (hw : IsContract w) (hw0 : w ≠ 0)
    (hV0 : S.VP (lin 0) ≤ S.VP w) :
    IsLeast ((fun F => mean F out - mean F w) '' S.lemma21Set w) (S.VP w) := by
  -- the constraint set is compact and nonempty, so the minimum is attained
  have hK : IsCompact (S.lemma21Set w) :=
    (isCompact_stdSimplex ℝ S.Y).inter_right (isClosed_le continuous_const (S.continuous_mean w))
  have hne : (S.lemma21Set w).Nonempty := by
    obtain ⟨a₀, ha₀, hu₀⟩ := S.exists_VA₀_eq w
    have ha₀A := S.A₀_sub a₀ ha₀
    refine ⟨a₀.1, ha₀A.1, ?_⟩
    rw [hu₀]
    simp only [agentU]
    linarith [ha₀A.2]
  obtain ⟨F, hF, hmin⟩ := hK.exists_isMinOn hne
    (((S.continuous_mean out).sub (S.continuous_mean w)).continuousOn)
  refine ⟨⟨F, hF, le_antisymm ?_ (S.VP_le_of_lemma21Set w hw hw0 hV0 hF)⟩, ?_⟩
  · exact S.le_VP_of_lemma21Set w fun G hG => isMinOn_iff.1 hmin G hG
  · rintro _ ⟨G, hG, rfl⟩
    exact S.VP_le_of_lemma21Set w hw hw0 hV0 hG

/-- **Lemma 2.1, equality.** If moreover `V_P(w) > 0`, every minimizer `F` of (2.2) has
`E_F[w(y)] = V_A(w|A₀)`: otherwise mixing `F` with `δ₀` would stay feasible and lower the
principal's payoff. -/
theorem lemma_2_1_eq (w : S.Y → ℝ) (hw : IsContract w) (hw0 : w ≠ 0)
    (hV0 : S.VP (lin 0) ≤ S.VP w) (hpos : 0 < S.VP w) {F : S.Y → ℝ}
    (hF : F ∈ S.lemma21Set w) (hmin : mean F out - mean F w = S.VP w) :
    mean F w = S.VA₀ w := by
  by_contra hne
  have hlt : S.VA₀ w < mean F w := lt_of_le_of_ne hF.2 (Ne.symm hne)
  obtain ⟨ε, hε, hε1, hεb⟩ := exists_small (sub_pos.2 hlt) (mean F w - w S.y0)
  have hG := mix_mem (single_mem_stdSimplex ℝ S.y0) hF.1 hε.le hε1
  have hmean (g : S.Y → ℝ) :
      mean (ε • (Pi.single S.y0 1 : S.Y → ℝ) + (1 - ε) • F) g =
        ε * g S.y0 + (1 - ε) * mean F g := by
    rw [mean_mix, mean_single]
  have hGset : ε • (Pi.single S.y0 1 : S.Y → ℝ) + (1 - ε) • F ∈ S.lemma21Set w :=
    ⟨hG, by rw [hmean]; linarith⟩
  have h := S.VP_le_of_lemma21Set w hw hw0 hV0 hGset
  rw [hmean, hmean, S.out_y0] at h
  have hw0' := hw S.y0
  nlinarith

end Setup

end CarrollProofs.C15
