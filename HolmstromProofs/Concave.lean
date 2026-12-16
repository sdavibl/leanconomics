/-
Real-analysis helpers shared by the `H79-R1` files: a function with negative second derivative
lies below its tangent lines, and its derivative is squeezed between unit differences.
-/
import Mathlib

namespace HolmstromProofs.H79R1

/-- A function with `φ'' < 0` lies below its tangent line at every point. -/
lemma tangent_le {φ : ℝ → ℝ} (h1 : Differentiable ℝ φ) (h2 : Differentiable ℝ (deriv φ))
    (h3 : ∀ w, deriv (deriv φ) w < 0) (w τ : ℝ) : φ (w + τ) ≤ φ w + τ * deriv φ w := by
  have hanti : Antitone (deriv φ) := antitone_of_deriv_nonpos h2 (fun x => (h3 x).le)
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope φ (show w + τ < w by linarith)
      h1.continuous.continuousOn h1.differentiableOn
    have hne : w - (w + τ) ≠ 0 := by intro h; linarith
    have e := (eq_div_iff hne).1 hd
    have e' : φ (w + τ) = φ w + τ * deriv φ ξ := by linear_combination e
    have hle : τ * deriv φ ξ ≤ τ * deriv φ w :=
      mul_le_mul_of_nonpos_left (hanti hξ.2.le) hτ.le
    linarith
  · simp
  · obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope φ (show w < w + τ by linarith)
      h1.continuous.continuousOn h1.differentiableOn
    have hne : w + τ - w ≠ 0 := by intro h; linarith
    have e := (eq_div_iff hne).1 hd
    have e' : φ (w + τ) = φ w + τ * deriv φ ξ := by linear_combination -e
    have hle : τ * deriv φ ξ ≤ τ * deriv φ w :=
      mul_le_mul_of_nonneg_left (hanti hξ.1.le) hτ.le
    linarith

/-- Two-sided bound on the derivative of a function with `φ'' < 0` by unit differences. -/
lemma deriv_bounds {φ : ℝ → ℝ} (h1 : Differentiable ℝ φ) (h2 : Differentiable ℝ (deriv φ))
    (h3 : ∀ w, deriv (deriv φ) w < 0) (w : ℝ) :
    φ (w + 1) - φ w ≤ deriv φ w ∧ deriv φ w ≤ φ w - φ (w - 1) := by
  have hp := tangent_le h1 h2 h3 w 1
  have hm := tangent_le h1 h2 h3 w (-1)
  rw [← sub_eq_add_neg] at hm
  constructor <;> linarith

end HolmstromProofs.H79R1
