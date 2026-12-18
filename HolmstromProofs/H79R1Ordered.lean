/-
`H79-R1` — risk aversion ordered above `a` (Arrow–Pratt): the far actions are excluded by a
non-strict condition.

Mathematical notes: `notas/H79R1-gap-farActions.md`, sections 24.7 and 25.

`lcs_far_excluded` (`H79R1Stable.lean`) asks `∫ η·q/U'(s) < 0` because the expansion of the
perturbation, `0 ≤ (σ_t − s)·U'(s) − t·η ≤ ε·|t|·|η|`, leaves an error `ε·t·T(b)·∫ |η|·q/U'(s)`
that the strict inequality has to absorb. If the agent is at least as risk averse at the high
actions as at `a` (`H(·, b) = φ_b ∘ H(·, a)` with `φ_b` concave, stated as the supergradient
inequality `RiskAversionOrderedAbove`), then, since the reference perturbs in utility at `a`
(`H(σ_t, a) = H(s, a) + t·η`), the gain of a high action is at most
`t·∫ η·H_w(s, b)·f_b/U'(s)` exactly, with no error term (`lco_delta_le`). So `∫ η·q/U'(s) ≤ 0`
suffices (`lco_far_excluded`).

Consequence: a stable profile that is **flat**, `q/U'(s) = γ₁·f_a` a.e., closes R1 by moving the
action (`lco_dominates_flat`): any direction with `∫ η f_a = 0` has `∫ η·q/U'(s) = 0`, and such a
direction with `∫ η (f_a' + κ f_a) = 1` and `∫ mrs·η·f_a` as low as needed exists without Borch,
or with Borch since then `R > 0` (`lco_move_direction`). This is the case `γ₃ = 0` of the knife
edge (`StableProfileKnife`).

Declarations with the `lco` prefix live in the reference's namespace, as in `H79R1Cliff.lean`.
-/
import HolmstromProofs.H79R1Move

open MeasureTheory Set Filter Topology

namespace Papers.Holmstrom1979

namespace GeneralSignalModel

variable {Y : Type*} [MeasurableSpace Y]

/-- **Risk aversion ordered above `a`** (flagged: a new case hypothesis, not in the paper; ours,
since 18/12). At every action `b > a` the agent is at least as risk averse as at `a`, in the sense
of Arrow–Pratt: `H(·, b) = φ_b ∘ H(·, a)` with `φ_b` concave and increasing. It is stated without
`φ_b`, as the supergradient inequality
`H(w', b) − H(w, b) ≤ (H_w(w, b)/H_w(w, a))·(H(w', a) − H(w, a))` for wages `w, w' ≥ c` with
`H_w(w, a) > 0`. It holds with equality for `H(w, b) = U(w) − V(b)` and for
`H(w, b) = g(b)·U(w) − V(b)` (`g > 0`). -/
def RiskAversionOrderedAbove (M : GeneralSignalModel Y) (a : ℝ) : Prop :=
  ∀ b ∈ M.A, a < b → ∀ w w' : ℝ, M.c ≤ w → M.c ≤ w' → 0 < deriv (fun v => M.H v a) w →
    M.H w' b - M.H w b ≤
      deriv (fun v => M.H v b) w / deriv (fun v => M.H v a) w * (M.H w' a - M.H w a)

/-- **Flat stable profile**: `q/U'(s)` is a.e. a multiple of the density at `a`. -/
def StableProfileFlat (M : GeneralSignalModel Y) (s : ℝ → ℝ) (a : ℝ) (q : ℝ × Y → ℝ) : Prop :=
  ∃ γ₁ : ℝ, ∀ᵐ p ∂M.ν, M.stableWeight s a q p = γ₁ * M.f p.1 p.2 a

namespace AuxR1Setup

variable {M : GeneralSignalModel Y} {s : ℝ → ℝ} {a : ℝ} {D : Set ℝ} (H : AuxR1Setup M s a D)
include H

omit H in
/-- The pointwise inequality behind `lco_delta_le`, on real numbers: with `u = U'(s) ≥ 1/K`,
`X ≤ (D/u)·(t·η)`, `f ≥ 0`, `t ≥ 0` and `|η| ≤ C`, the term `X·f` is at most
`t·T·η·q/u + t·C·K·|D·f − T·q|`. -/
lemma lco_real_bound {X D u f η q T t C K : ℝ} (hK : 0 < K) (hu : K⁻¹ ≤ u) (hf : 0 ≤ f)
    (ht : 0 ≤ t) (hηC : |η| ≤ C) (hX : X ≤ D / u * (t * η)) :
    X * f ≤ t * T * (η * (q / u)) + t * (C * K) * |D * f - T * q| := by
  have hupos : 0 < u := lt_of_lt_of_le (inv_pos.2 hK) hu
  have h1 : X * f ≤ D / u * (t * η) * f := mul_le_mul_of_nonneg_right hX hf
  have e1 : D / u * (t * η) * f = t * T * (η * (q / u)) + t * (η * (D * f - T * q)) / u := by
    ring
  have h2 : η * (D * f - T * q) ≤ |η| * |D * f - T * q| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |η| * |D * f - T * q| ≤ C * |D * f - T * q| :=
    mul_le_mul_of_nonneg_right hηC (abs_nonneg _)
  have hKu : 1 ≤ K * u := by
    have := mul_le_mul_of_nonneg_left hu hK.le
    rwa [mul_inv_cancel₀ hK.ne'] at this
  have hC0 : 0 ≤ C := (abs_nonneg η).trans hηC
  have h4 : t * (η * (D * f - T * q)) / u ≤ t * (C * K) * |D * f - T * q| := by
    rw [div_le_iff₀ hupos]
    have h5 : t * (η * (D * f - T * q)) ≤ t * (C * |D * f - T * q|) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) ht
    have h6 : t * (C * |D * f - T * q|) ≤ t * (C * K) * |D * f - T * q| * u := by
      have e : t * (C * K) * |D * f - T * q| * u = t * (C * |D * f - T * q|) * (K * u) := by
        ring
      rw [e]
      calc t * (C * |D * f - T * q|) = t * (C * |D * f - T * q|) * 1 := (mul_one _).symm
        _ ≤ t * (C * |D * f - T * q|) * (K * u) :=
          mul_le_mul_of_nonneg_left hKu (by positivity)
    linarith
  linarith

/-- **Exact bound on a high action's utility** under ordered risk aversion: for `t ≥ 0` the gain
of an action `b > a` is at most `t·(T·∫ η·q/U'(s) + C·K·∫ |r_b|)`, where `r_b` is the remainder of
the profile over the band `[c + 1/K, d + K]`. No expansion error appears. -/
lemma lco_delta_le (hord : M.RiskAversionOrderedAbove a) {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ}
    (hηm : AEStronglyMeasurable η M.ν)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : |t| * (C + 1) ≤ ((n : ℝ) + 1)⁻¹ ^ 2 / 2)
    {b : ℝ} (hb : b ∈ M.A) (hab : a < b) {q : ℝ × Y → ℝ} {T : ℝ}
    (hI1 : Integrable (fun p => η p * M.stableWeight s a q p) M.ν)
    (hri : Integrable ({p : ℝ × Y | s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹) (M.d + ((n : ℝ) + 1))}.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p)) M.ν) :
    M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
      M.agentEU (payoffOnly s) b ≤
    t * (T * ∫ p, η p * M.stableWeight s a q p ∂M.ν +
      C * ((n : ℝ) + 1) *
        ∫ p, |{p : ℝ × Y | s p.1 ∈ Icc (M.c + ((n : ℝ) + 1)⁻¹) (M.d + ((n : ℝ) + 1))}.indicator
          (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) p| ∂M.ν) := by
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  set B : Set (ℝ × Y) := {p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)} with hB
  set r : ℝ × Y → ℝ := B.indicator
    (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) with hr
  set σ := SignalModel.auxGenPert (M.auxR1Shadow a) s η t with hσ
  have hσc := H.pert_inClass hηm hC hn ht
  rw [H.agentEU_sub hσc hb]
  have hli : Integrable (fun p => (M.H (σ p.1 p.2) b - M.H (s p.1) b) * M.f p.1 p.2 b) M.ν := by
    have := (hσc.2 b hb).sub (H.hsb.1.1.2 b hb)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, payoffOnly]; ring
  set F : ℝ × Y → ℝ := fun p => (t * T) * (η p * M.stableWeight s a q p) +
    (t * (C * K)) * |r p| with hF
  have hFi : Integrable F M.ν := (hI1.const_mul _).add (hri.abs.const_mul _)
  have hFint : ∫ p, F p ∂M.ν = t * (T * ∫ p, η p * M.stableWeight s a q p ∂M.ν +
      C * K * ∫ p, |r p| ∂M.ν) := by
    have i1 := hI1.const_mul (t * T)
    have i3 := hri.abs.const_mul (t * (C * K))
    rw [hF, integral_add i1 i3, integral_const_mul, integral_const_mul]
    ring
  rw [← hFint]
  refine integral_mono_ae hli hFi ?_
  filter_upwards [H.pert_ae hC hn ht, hC, H.support hb, hn] with p hp hCp hfp hnp
  by_cases hpg : p ∈ auxR1Good M s a D n
  · have hu := H.good_Hw_pos hpg
    have hpB : p ∈ B := ⟨hpg.1.2.1, (good_s_mem hpg).2⟩
    have hupos : 0 < deriv (fun w => M.H w a) (s p.1) := lt_of_lt_of_le (by positivity) hu
    have hX := hord b hb hab (s p.1) (σ p.1 p.2) (good_s_mem hpg).1 hp.2.1.1 hupos
    rw [hp.1, add_sub_cancel_left] at hX
    have hreal := lco_real_bound (q := q p) (T := T) hKpos hu hfp.le ht0 hCp hX
    have hrp : r p = deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p := by
      rw [hr, Set.indicator_of_mem hpB]
    simp only [hF, hrp, stableWeight]
    linarith
  · rw [hp.2.2.2.2.1 hpg, sub_self, zero_mul]
    simp only [hF, hnp hpg, zero_mul, mul_zero, zero_add]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hCp
    positivity

/-- **Far actions are excluded under ordered risk aversion**, for `t ≥ 0`, along any bounded
direction on a good set with `∫ η·q/U'(s) ≤ 0` (non-strict): the term `T(b)·∫ η·q/U'(s)` is
nonpositive, and the remainder, at most `C₀` times the slack of the action, costs at most half that
slack for small `t`. -/
lemma lco_far_excluded (hord : M.RiskAversionOrderedAbove a) {q : ℝ × Y → ℝ}
    (hst : M.TemptationProfileStable s a q)
    {η : ℝ × Y → ℝ} {C : ℝ} {n : ℕ} (hηm : AEStronglyMeasurable η M.ν) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ p ∂M.ν, |η p| ≤ C) (hn : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0)
    (h4 : ∫ p, η p * M.stableWeight s a q p ∂M.ν ≤ 0) : lcFarExclPos M s a η := by
  intro ρ hρ
  set K : ℝ := (n : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨-, C₀, hC₀⟩ := hst.2.2 K⁻¹ (M.d + K) ρ (by positivity) hρ
  obtain ⟨δ₀, hδ₀, hsep⟩ := H.hsep ρ hρ
  have hI1 := H.lcs_weight_integrable hst hηm hC hn
  set L₄ : ℝ := ∫ p, η p * M.stableWeight s a q p ∂M.ν with hL₄
  set C₀' : ℝ := max C₀ 0 with hC₀'
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  set C' : ℝ := K ^ 2 * C * (M.agentEU (payoffOnly s) a - M.H M.c a) with hC'
  set Q : ℝ := |C'| + C + 1 with hQ
  have hQpos : 0 < Q := by positivity
  set P : ℝ := 2 * (C * K * C₀') + 1 with hP
  have hPpos : 0 < P := by positivity
  refine ⟨min (min (K⁻¹ ^ 2 / 2 / (C + 1)) (1 / P)) (δ₀ / (4 * Q)), by positivity,
    fun t ht0 ht b hb hab => ?_⟩
  have hta : |t| = t := abs_of_nonneg ht0
  have ht1 : |t| * (C + 1) ≤ K⁻¹ ^ 2 / 2 := by
    have := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [hta]
    rwa [le_div_iff₀ (by linarith)] at this
  have htP : t * P ≤ 1 := by
    have := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hPpos] at this
  have ht2 : Q * |t| ≤ δ₀ / 4 := by
    have := ht.trans (min_le_right _ _)
    rw [hta]
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hW := H.pert_agentEU_a hηm hC hn ht1
  have hℓ := H.phi_abs_le hC H.haA
  have hlow : M.agentEU (payoffOnly s) a - C * |t| ≤
      M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) a := by
    rw [hW]
    have : -(C * |t|) ≤ t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν := by
      have h1 := neg_abs_le (t * ∫ p, η p * M.f p.1 p.2 a ∂M.ν)
      rw [abs_mul] at h1
      have h2 : |t| * |∫ p, η p * M.f p.1 p.2 a ∂M.ν| ≤ |t| * C :=
        mul_le_mul_of_nonneg_left hℓ (abs_nonneg t)
      linarith
    linarith
  have hsb := hsep b hb hab
  have hCt : C * |t| ≤ Q * |t| :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C']) (abs_nonneg t)
  rcases lt_or_ge b a with hba | hba
  · have := H.far_below hηm hC0 hC hn ht1 hb hba
    have h1 : C' * |t| ≤ |C'| * |t| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg t)
    have h2 : (|C'| + C) * |t| ≤ Q * |t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
    have e : ((n : ℝ) + 1) ^ 2 * C * |t| * (M.agentEU (payoffOnly s) a - M.H M.c a) =
        C' * |t| := by rw [hC']; ring
    rw [e] at this
    nlinarith
  · have hab' : a + ρ ≤ b := by
      rw [abs_of_nonneg (by linarith)] at hab; linarith
    have hab'' : a < b := by linarith
    obtain ⟨T, hT, hri, hrC⟩ := hC₀ b hb hab'
    have hΔ := H.lco_delta_le hord hηm hC hn ht0 ht1 hb hab'' hI1 hri
    rw [← hL₄] at hΔ
    set S : ℝ := M.agentEU (payoffOnly s) a - M.agentEU (payoffOnly s) b with hS
    have hS0 : δ₀ ≤ S := by rw [hS]; linarith
    have hS0' : 0 ≤ S := by linarith
    have h3 : T * L₄ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT h4
    have h4' : C * K * ∫ p, |{p : ℝ × Y | s p.1 ∈ Icc (M.c + K⁻¹) (M.d + K)}.indicator
        (fun p => deriv (fun w => M.H w b) (s p.1) * M.f p.1 p.2 b - T * q p) p| ∂M.ν ≤
        C * K * (C₀' * S) :=
      mul_le_mul_of_nonneg_left
        (hrC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0')) (by positivity)
    have h5 : M.agentEU (SignalModel.auxGenPert (M.auxR1Shadow a) s η t) b -
        M.agentEU (payoffOnly s) b ≤ t * (C * K * (C₀' * S)) := by
      refine hΔ.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) ht0
    have h7 : t * (C * K * C₀') ≤ 1 / 2 := by
      have e2 : t * P = 2 * (t * (C * K * C₀')) + t := by rw [hP]; ring
      linarith
    have h6 : t * (C * K * (C₀' * S)) ≤ S / 2 := by
      have e : t * (C * K * (C₀' * S)) = (t * (C * K * C₀')) * S := by ring
      have h8 := mul_le_mul_of_nonneg_right h7 hS0'
      rw [e]
      linarith
    clear h4' h3 hΔ hri hrC hI1
    linarith

/-- **A direction that moves the action up with a low risk-sharing cost.** For a level `lam`, if
`lam > 0` or there is no global Borch, some bounded direction on a good set has `∫ η f_a = 0`,
`∫ η (f_a' + κ f_a) = 1` and `∫ mrs·η·f_a < lam`. Four-functional alternative with weights
`f_a' + κ f_a`, `f_a` and twice `mrs·f_a − lam·(f_a' + κ f_a)`: a certificate makes the score at
`a` a function of `x` (against `no16`), or gives Borch with `lam·(ψ₃ + ψ₄) = ψ₁ ≤ 0`. -/
lemma lco_move_direction {lam : ℝ}
    (hlam : 0 < lam ∨ ¬ ∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α) :
    ∃ (η : ℝ × Y → ℝ) (C : ℝ) (n : ℕ), AEStronglyMeasurable η M.ν ∧ 0 ≤ C ∧
      (∀ᵐ p ∂M.ν, |η p| ≤ C) ∧ (∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η p = 0) ∧
      ∫ p, η p * M.f p.1 p.2 a ∂M.ν = 0 ∧
      ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν = 1 ∧
      ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η p * M.f p.1 p.2 a ∂M.ν < lam := by
  classical
  set E := auxR1Good M s a D with hEdef
  have hE : Monotone E := H.good_mono
  have hw₁ : ∀ n, IntegrableOn (fun p : ℝ × Y => M.f p.1 p.2 a) (E n) M.ν :=
    fun n => (H.hdens a H.haA).1.integrableOn
  have hw₂ : ∀ n, IntegrableOn
      (fun p : ℝ × Y => M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) (E n) M.ν := by
    intro n
    refine H.hreg.1.integrableOn.add ?_
    refine Integrable.bdd_mul (c := ((n : ℝ) + 1) ^ 2) (H.hdens a H.haA).1.restrict
      H.aemeas_kappa.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact H.good_kappa hp
  have hw₃ : ∀ n, IntegrableOn
      (fun p : ℝ × Y => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a)
      (E n) M.ν := by
    intro n
    refine Integrable.bdd_mul (c := (n : ℝ) + 1) (H.hdens a H.haA).1.restrict
      H.aemeas_mrs.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ (H.good_null n)] with p hp
    rw [Real.norm_eq_abs]; exact hp.1.2.2.2.2.1
  have hg₃ : ∀ n, IntegrableOn
      (fun p : ℝ × Y => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
        lam * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) (E n) M.ν :=
    fun n => (hw₃ n).sub ((hw₂ n).const_mul lam)
  rcases aux_four_alternative hE H.good_null H.good_cover hw₂ hw₁ hg₃ hg₃ with
    ⟨η, hηT, h1, h2, h3, -⟩ | ⟨ψ₁, ψ₂, ψ₃, ψ₄, hψ₁, hψ₃, hψ₄, hψ, hid⟩
  · have iw₂ : Integrable (fun p => η p *
        (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) M.ν :=
      aux_gen_integrable_mul_of_mem hw₂ hηT
    have iw₃ : Integrable (fun p => η p *
        (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a)) M.ν :=
      aux_gen_integrable_mul_of_mem hw₃ hηT
    obtain ⟨hm, ⟨C₁, hC₁⟩, ⟨n, hn⟩⟩ := hηT
    set I₂ : ℝ := ∫ p, η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) ∂M.ν
      with hI₂
    set I₃ : ℝ := ∫ p, η p * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) ∂M.ν
      with hI₃
    have h3' : ∫ p, η p * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
        lam * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) ∂M.ν =
        I₃ - lam * I₂ := by
      have e : (fun p => η p * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
          lam * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a))) =
          fun p => η p * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) -
            lam * (η p * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) := by
        funext p; ring
      rw [e, integral_sub iw₃ (iw₂.const_mul lam), integral_const_mul]
    rw [h3'] at h3
    set c : ℝ := I₂⁻¹ with hc
    have hcpos : 0 < c := inv_pos.2 h1
    set C : ℝ := max C₁ 0 with hCdef
    have hC0 : 0 ≤ C := le_max_right _ _
    have hC : ∀ᵐ p ∂M.ν, |η p| ≤ C := by
      filter_upwards [hC₁] with p hp
      rw [← Real.norm_eq_abs]; exact hp.trans (le_max_left _ _)
    set η' : ℝ × Y → ℝ := fun p => c * η p with hη'
    have hm' : AEStronglyMeasurable η' M.ν := hm.const_mul c
    have hC' : ∀ᵐ p ∂M.ν, |η' p| ≤ c * C := by
      filter_upwards [hC] with p hp
      simp only [hη', abs_mul, abs_of_pos hcpos]
      exact mul_le_mul_of_nonneg_left hp hcpos.le
    have hn' : ∀ᵐ p ∂M.ν, p ∉ auxR1Good M s a D n → η' p = 0 := by
      filter_upwards [hn] with p hp hpg
      simp only [hη', hp hpg, mul_zero]
    have hint : ∀ w : ℝ × Y → ℝ, ∫ p, η' p * w p ∂M.ν = c * ∫ p, η p * w p ∂M.ν := by
      intro w
      rw [← integral_const_mul]
      congr 1; funext p; simp only [hη']; ring
    have hcS : c * I₂ = 1 := by rw [hc]; exact inv_mul_cancel₀ h1.ne'
    refine ⟨η', c * C, n, hm', by positivity, hC', hn', ?_, ?_, ?_⟩
    · rw [hint (fun p => M.f p.1 p.2 a), h2, mul_zero]
    · rw [hint (fun p => M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)]
      exact hcS
    · have e : ∫ p, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * η' p * M.f p.1 p.2 a ∂M.ν =
          c * I₃ := by
        rw [hI₃, ← hint (fun p => SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 *
          M.f p.1 p.2 a)]
        congr 1; funext p; ring
      rw [e]
      have i1 : c * I₃ < c * (lam * I₂) := mul_lt_mul_of_pos_left (by linarith) hcpos
      have e2 : c * (lam * I₂) = lam := by rw [mul_left_comm, hcS, mul_one]
      linarith
  · exfalso
    have key : ∀ᵐ p ∂M.ν, (ψ₁ - lam * (ψ₃ + ψ₄)) *
        (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) + ψ₂ * M.f p.1 p.2 a +
        (ψ₃ + ψ₄) * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a) = 0 := by
      filter_upwards [hid] with p hp
      have hp' : ψ₁ * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a) +
          ψ₂ * M.f p.1 p.2 a +
          ψ₃ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
            lam * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) +
          ψ₄ * (SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 * M.f p.1 p.2 a -
            lam * (M.fa p.1 p.2 a + auxR1Kappa M s a p.1 * M.f p.1 p.2 a)) = 0 := hp
      linear_combination hp'
    by_cases hd : ψ₁ - lam * (ψ₃ + ψ₄) = 0
    · have hs : ψ₃ + ψ₄ ≠ 0 := by
        intro h0
        have h3' : ψ₃ = 0 := by linarith
        have h4' : ψ₄ = 0 := by linarith
        have h1' : ψ₁ = 0 := by rw [h0, mul_zero, sub_zero] at hd; exact hd
        rcases hψ with h | h | h
        · exact h h1'
        · exact h h3'
        · exact h h4'
      have hspos : 0 < ψ₃ + ψ₄ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      rcases hlam with hl | hnb
      · have : 0 < lam * (ψ₃ + ψ₄) := mul_pos hl hspos
        linarith
      · apply hnb
        refine ⟨-ψ₂ / (ψ₃ + ψ₄), ?_⟩
        filter_upwards [key, H.support H.haA] with p hp hfp
        rw [hd, zero_mul, zero_add] at hp
        have e : (ψ₃ + ψ₄) * (-ψ₂ / (ψ₃ + ψ₄)) = -ψ₂ := by field_simp
        have k : (ψ₃ + ψ₄) * ((SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 -
            -ψ₂ / (ψ₃ + ψ₄)) * M.f p.1 p.2 a) = 0 := by
          linear_combination hp - M.f p.1 p.2 a * e
        have k2 := (mul_eq_zero.1 ((mul_eq_zero.1 k).resolve_left hs)).resolve_right hfp.ne'
        linarith
    · refine H.lcs_not_score (φ := fun x => -(ψ₂ + (ψ₃ + ψ₄) * SignalModel.auxGenMrs
        (M.auxR1Shadow a) s x) / (ψ₁ - lam * (ψ₃ + ψ₄)) - auxR1Kappa M s a x) ?_
      filter_upwards [key] with p hp
      have e : (ψ₁ - lam * (ψ₃ + ψ₄)) * (-(ψ₂ + (ψ₃ + ψ₄) *
          SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) / (ψ₁ - lam * (ψ₃ + ψ₄))) =
          -(ψ₂ + (ψ₃ + ψ₄) * SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) := by
        field_simp
      have k : (ψ₁ - lam * (ψ₃ + ψ₄)) * (M.fa p.1 p.2 a - (-(ψ₂ + (ψ₃ + ψ₄) *
          SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1) / (ψ₁ - lam * (ψ₃ + ψ₄)) -
            auxR1Kappa M s a p.1) * M.f p.1 p.2 a) = 0 := by
        linear_combination hp - M.f p.1 p.2 a * e
      exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_left hd)

/-- **A flat stable profile closes R1 under ordered risk aversion.** If `q/U'(s) = γ₁·f_a` a.e.,
every direction with `∫ η f_a = 0` has `∫ η·q/U'(s) = 0`, so the far actions are excluded
(`lco_far_excluded`); a direction with `∫ η (f_a' + κ f_a) = 1` and `∫ mrs·η·f_a` below
`min (R·c) (R·B)` exists (`lco_move_direction`: without Borch, or with Borch since then `R > 0`),
and moving the action up dominates (`lcm_dominates_move`). -/
lemma lco_dominates_flat (hRE : auxR1RouteE M s a) (hRI : auxR1RouteI M s a)
    (hord : M.RiskAversionOrderedAbove a) {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q)
    (hflat : M.StableProfileFlat s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨γ₁, hγ⟩ := hflat
  obtain ⟨c, hc, B, hB, hmove⟩ := H.lcm_dominates_move hRE hRI
  set R : ℝ := ∫ p, M.G (p.1 - s p.1) * M.fa p.1 p.2 a ∂M.ν with hR
  have hlam : 0 < min (1 * R * c) (1 * R * B) ∨
      ¬ ∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α := by
    by_cases hb : ∃ α : ℝ, ∀ᵐ p ∂M.ν, SignalModel.auxGenMrs (M.auxR1Shadow a) s p.1 = α
    · left
      obtain ⟨α, hα⟩ := hb
      have hRp : 0 < R := (H.R_pos hα).2
      simp only [one_mul]
      exact lt_min (mul_pos hRp hc) (mul_pos hRp hB)
    · exact Or.inr hb
  obtain ⟨η, C, n, hm, hC0, hC, hn, h1, h2, h3⟩ := H.lco_move_direction hlam
  have h4 : ∫ p, η p * M.stableWeight s a q p ∂M.ν ≤ 0 := by
    have e : (fun p => η p * M.stableWeight s a q p) =ᵐ[M.ν]
        fun p => γ₁ * (η p * M.f p.1 p.2 a) := by
      filter_upwards [hγ] with p hp
      rw [hp]; ring
    rw [integral_congr_ae e, integral_const_mul, h1, mul_zero]
  exact hmove 1 (Or.inl rfl) η C n (H.lco_far_excluded hord hst hm hC0 hC hn h4) hm hC0 hC hn
    h1 h2 (h3.trans_le (min_le_left _ _)) (h3.trans_le (min_le_right _ _))

end AuxR1Setup

/-- **R1 from a flat stable profile under ordered risk aversion**: `RouteE`, `RouteI`,
`RiskAversionOrderedAbove a` and a stable profile `q` with `q/U'(s) = γ₁·f_a` a.e. -/
lemma lco_dominates_of_flat (M : GeneralSignalModel Y) (hdens : M.Density)
    (hderiv : M.DerivsWellDefined)
    (hFa : M.FaNonpos) (h21 : M.InFootnote21Class) (hGconc : M.PrincipalConcave)
    (s : ℝ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBest s a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A) (hconc : M.AgentRiskAverse)
    (hH2 : M.MarginalDisutilityPos) (hH1 : M.AgentMarginalUtilityPosAt s a)
    (hH1d : M.AgentMarginalUtilityDifferentiableAt s a) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a) (hquadlb : M.AgentChoiceQuadraticLowerBound s a)
    (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hinf : IsInformative M.A M.ν M.f)
    (hRE : M.auxR1RouteE s a) (hRI : M.auxR1RouteI s a)
    (hord : M.RiskAversionOrderedAbove a)
    {q : ℝ × Y → ℝ} (hst : M.TemptationProfileStable s a q) (hflat : M.StableProfileFlat s a q) :
    ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  obtain ⟨D, hDA, hDc, hAD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace M.A).exists_countable_dense_subset
  have H : AuxR1Setup M s a D := ⟨hdens, hderiv, hFa, h21, hGconc, hsb, hinterior, hband, hG,
    hA, hconc, hH2, hH1, hH1d, hsep, hquad, hquadlb, hreg, hzf, hinf, hDA, hAD, hDc⟩
  exact H.lco_dominates_flat hRE hRI hord hst hflat

/-- **Separable utility is ordered.** If `H(w, b) = g(b)·U(w) − V(b)` with `g(a) > 0` and `U`
differentiable, then `RiskAversionOrderedAbove a` holds, with equality in the supergradient
inequality. This covers the additively separable case (`g ≡ 1`). -/
lemma riskAversionOrderedAbove_of_separable {M : GeneralSignalModel Y} {a : ℝ}
    {g V U : ℝ → ℝ} (hga : 0 < g a) (hU : Differentiable ℝ U)
    (hH : ∀ w b, M.H w b = g b * U w - V b) : M.RiskAversionOrderedAbove a := by
  intro b _ _ w w' _ _ hpos
  have hd : ∀ b', deriv (fun v => M.H v b') w = g b' * deriv U w := by
    intro b'
    have : (fun v => M.H v b') = fun v => g b' * U v - V b' := funext fun v => hH v b'
    rw [this, deriv_sub_const, deriv_const_mul _ (hU w)]
  rw [hd a] at hpos
  have hUw : 0 < deriv U w := by
    by_contra hneg
    push Not at hneg
    have : g a * deriv U w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hga.le hneg
    linarith
  rw [hd b, hd a, hH w' b, hH w b, hH w' a, hH w a]
  have e : g b * deriv U w / (g a * deriv U w) * (g a * U w' - V a - (g a * U w - V a)) =
      g b * U w' - V b - (g b * U w - V b) := by
    field_simp
    ring
  rw [e]

end GeneralSignalModel

end Papers.Holmstrom1979
