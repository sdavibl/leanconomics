/-
Carroll (2015), "Robustness and Linear Contracts": the basic model of Section 2.2 (numbering of
the December 2012 working paper), with a finite output set.

* `Y` is a finite set of outputs with `min Y = 0`: `0 ∈ Y` and every output is nonnegative.
* An action is a pair `(F, c)`: an output distribution `F ∈ Δ(Y)` and a cost `c ≥ 0`.
* A technology is a compact set of actions; the principal knows a finite nonempty set `A₀` of
  actions and believes the technology may be any compact superset of `A₀`.
* A contract is a payment `w : Y → ℝ` with `w ≥ 0` (limited liability). Continuity is vacuous
  because `Y` is finite.
* The agent maximizes `E_F[w] - c` and breaks ties in favor of the principal, who gets
  `E_F[y - w]`. The principal's guarantee `VP w` is the infimum over all admissible technologies.
-/
import Mathlib

open Finset

namespace CarrollProofs.C15

/-- An action `(F, c)`: an output distribution and a cost. -/
abbrev Action (Y : Finset ℝ) := (Y → ℝ) × ℝ

/-- Feasible actions: `F ∈ Δ(Y)` and `c ≥ 0`. -/
def Actions (Y : Finset ℝ) : Set (Action Y) := {a | a.1 ∈ stdSimplex ℝ Y ∧ 0 ≤ a.2}

variable {Y : Finset ℝ}

/-- Expectation of `g` under the distribution `F`. -/
def mean (F g : Y → ℝ) : ℝ := ∑ i, F i * g i

/-- The output value `y`. -/
def out : Y → ℝ := fun i => (i : ℝ)

/-- The linear contract `w(y) = α y`. -/
def lin (α : ℝ) : Y → ℝ := fun i => α * (i : ℝ)

/-- Limited liability: a contract pays a nonnegative amount at every output. -/
def IsContract (w : Y → ℝ) : Prop := ∀ i, 0 ≤ w i

/-- The agent's expected utility `E_F[w] - c`. -/
def agentU (w : Y → ℝ) (a : Action Y) : ℝ := mean a.1 w - a.2

/-- The principal's expected payoff `E_F[y - w(y)] = E_F[y] - E_F[w]`. -/
def principalU (w : Y → ℝ) (a : Action Y) : ℝ := mean a.1 out - mean a.1 w

/-- The agent's choice set `A*(w|A)`: the actions of `A` that maximize his utility. -/
def best (w : Y → ℝ) (A : Set (Action Y)) : Set (Action Y) :=
  {a | a ∈ A ∧ ∀ b ∈ A, agentU w b ≤ agentU w a}

/-- `V_P(w|A)`: the principal's payoff when the agent breaks ties in her favor. -/
noncomputable def VPA (w : Y → ℝ) (A : Set (Action Y)) : ℝ := sSup (principalU w '' best w A)

/-- A technology: a compact set of feasible actions. -/
def IsTech (A : Set (Action Y)) : Prop := IsCompact A ∧ A ⊆ Actions Y

/-- The data of the model: the output set and the known technology `A₀`. -/
structure Setup where
  /-- The finite output set. -/
  Y : Finset ℝ
  zero_mem : (0 : ℝ) ∈ Y
  nonneg : ∀ y ∈ Y, 0 ≤ y
  /-- The actions known to the principal. -/
  A₀ : Finset (Action Y)
  A₀_nonempty : A₀.Nonempty
  A₀_sub : ∀ a ∈ A₀, a ∈ Actions Y

namespace Setup

variable (S : Setup)

/-- The technologies the principal considers possible: compact supersets of `A₀`. -/
def Admissible (A : Set (Action S.Y)) : Prop := IsTech A ∧ (↑S.A₀ : Set (Action S.Y)) ⊆ A

/-- The principal's guarantee `V_P(w) = inf_{A ⊇ A₀} V_P(w|A)`. -/
noncomputable def VP (w : S.Y → ℝ) : ℝ := ⨅ A : {A // S.Admissible A}, VPA w A.1

/-- Nontriviality: some known action has `E_F[y] - c > 0`. -/
def Nontrivial : Prop := ∃ a ∈ S.A₀, 0 < mean a.1 out - a.2

/-- The output `0`, as an element of `Y`. -/
def y0 : S.Y := ⟨0, S.zero_mem⟩

/-- The largest output. -/
noncomputable def ymax : ℝ := S.Y.max' ⟨0, S.zero_mem⟩

/-- The largest output, as an element of `Y`. -/
noncomputable def yTop : S.Y := ⟨S.ymax, S.Y.max'_mem _⟩

lemma out_y0 : out S.y0 = 0 := rfl

lemma out_yTop : out S.yTop = S.ymax := rfl

lemma out_nonneg (i : S.Y) : 0 ≤ out i := S.nonneg i.1 i.2

lemma out_le_ymax (i : S.Y) : out i ≤ S.ymax := S.Y.le_max' i.1 i.2

lemma ymax_nonneg : 0 ≤ S.ymax := S.out_le_ymax S.y0

end Setup

/-! ### Expectations -/

lemma mean_le {F : Y → ℝ} (hF : F ∈ stdSimplex ℝ Y) {g : Y → ℝ} {B : ℝ} (h : ∀ i, g i ≤ B) :
    mean F g ≤ B := by
  calc mean F g ≤ ∑ i, F i * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hF.1 i)
    _ = B := by rw [← Finset.sum_mul, hF.2, one_mul]

lemma le_mean {F : Y → ℝ} (hF : F ∈ stdSimplex ℝ Y) {g : Y → ℝ} {B : ℝ} (h : ∀ i, B ≤ g i) :
    B ≤ mean F g := by
  calc B = ∑ i, F i * B := by rw [← Finset.sum_mul, hF.2, one_mul]
    _ ≤ mean F g := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hF.1 i)

lemma mean_nonneg {F : Y → ℝ} (hF : F ∈ stdSimplex ℝ Y) {g : Y → ℝ} (h : ∀ i, 0 ≤ g i) :
    0 ≤ mean F g :=
  le_mean hF h

lemma abs_mean_le {F : Y → ℝ} (hF : F ∈ stdSimplex ℝ Y) (g : Y → ℝ) :
    |mean F g| ≤ ∑ i, |g i| := by
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hF.1 i)]
  have h1 : F i ≤ 1 := hF.2 ▸ Finset.single_le_sum (fun j _ => hF.1 j) (Finset.mem_univ i)
  exact mul_le_of_le_one_left (abs_nonneg _) h1

lemma mean_lin (F : Y → ℝ) (α : ℝ) : mean F (lin α) = α * mean F out := by
  unfold mean lin out
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma mean_single (j : Y) (g : Y → ℝ) : mean (Pi.single j 1) g = g j := by
  simp [mean, Pi.single_apply]

lemma mean_mix (t s : ℝ) (F G g : Y → ℝ) :
    mean (t • F + s • G) g = t * mean F g + s * mean G g := by
  unfold mean
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma mix_mem {F G : Y → ℝ} (hF : F ∈ stdSimplex ℝ Y) (hG : G ∈ stdSimplex ℝ Y) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • F + (1 - t) • G ∈ stdSimplex ℝ Y :=
  convex_stdSimplex ℝ Y hF hG ht0 (by linarith) (by ring)

lemma isContract_lin {α : ℝ} (hα : 0 ≤ α) (S : Setup) : IsContract (lin α : S.Y → ℝ) :=
  fun i => mul_nonneg hα (S.out_nonneg i)

lemma principalU_lin (α : ℝ) (a : Action Y) : principalU (lin α) a = (1 - α) * mean a.1 out := by
  rw [principalU, mean_lin]; ring

lemma agentU_lin (α : ℝ) (a : Action Y) : agentU (lin α) a = α * mean a.1 out - a.2 := by
  rw [agentU, mean_lin]

end CarrollProofs.C15
