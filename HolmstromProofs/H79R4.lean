/-
Holmström (1979), "Moral Hazard and Observability", *Remarks:* (4), p. 86 — item `H79-R4-P-conc`
of the reference ledger (`ledger/paper-reference/Holmstrom1979.md` in `formal-economics`).

*Remarks:* (4) is *Proposition 3.* for an additional signal `y₂` when a signal `y₁` is already
observed. The reference states it as
`Papers.Holmstrom1979.SignalModel.valuable_given_iff_informative_given_of_riskAverse`
(`Papers/Holmstrom1979/ValueOfAdditionalSignal.lean`) and proves it except for one `sorry`, in
`aux_r4_ce_integrable_residual_unconfined` (`Papers/Holmstrom1979/AdditionalSignalCertaintyEquivalent.lean`).
That `sorry` is the twin of the one in *Proposition 3.* (`HolmstromProofs/H79P3.lean`): the
certainty-equivalent rule `t(x, y₁)` must give the principal an integrable utility at `a'` when
`G(x − c) f(·, a')` is not integrable. This file does not edit the reference.

Contents:

* `not_dominates_given_of_noninformativeGiven_of_topLight` — proved: under `PrincipalTopLight`
  (`HolmstromProofs/H79P3.lean`), a signal `y₂` noninformative given `y₁` has no value.
* `valuable_given_iff_informative_given_of_topLight` — **alternative proposal, flagged**:
  *Remarks:* (4) with every hypothesis of the reference plus `PrincipalTopLight`; proved, no
  `sorry`.
* `valuable_given_iff_informative_given_of_boundedPayoff` — the same with a bounded payoff.
-/
import Papers.Holmstrom1979.ValueOfAdditionalSignal
import HolmstromProofs.H79P3

open MeasureTheory Set Filter Topology

namespace HolmstromProofs.H79R4

open Papers.Holmstrom1979 HolmstromProofs.H79P3

variable {Y₁ Y₂ : Type*} [MeasurableSpace (Y₁ × Y₂)] {M : SignalModel (Y₁ × Y₂)}

/-- Under `PrincipalTopLight`, a signal `y₂` noninformative given `y₁` has no value: no rule on
`(x, y₁, y₂)` strictly Pareto dominates the second best on `(x, y₁)`. This is the reference's
`aux_r4_not_dominates_of_noninformativeGiven` with its integrability step taken from the light tail
instead of the case split that ends in `sorry`. -/
theorem not_dominates_given_of_noninformativeGiven_of_topLight (hM : M.Standing)
    (hU : M.AgentMarginalUtilityNonneg) (hG : M.PrincipalMarginalUtilityPos)
    {s : ℝ → Y₁ → ℝ} {a : ℝ} (hsb : M.IsSecondBestGiven s a)
    (hni : IsNoninformativeGiven M.A M.ν M.f) (htop : PrincipalTopLight M) :
    ¬ ∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a := by
  rintro ⟨σ, a', hdom⟩
  obtain ⟨hσ, hσG, ⟨ha', hmax⟩, hP, hW⟩ := hdom
  obtain ⟨𝒢, h𝒢, hfst, hρ, hκ⟩ := SignalModel.aux_r4_sigma_algebra hM ha'
  obtain ⟨t, ht, htW, htF⟩ := SignalModel.aux_r4_ce_rule
    (fun p : ℝ × (Y₁ × Y₂) => (p.1, p.2.1)) hM hU hσ ha' h𝒢 hfst hρ (hκ hni)
  obtain ⟨L, hL, hLt, hLσ⟩ := SignalModel.aux_r4_ce_principal
    (fun p : ℝ × (Y₁ × Y₂) => (p.1, p.2.1)) hM hU hG hσ ha' hσG h𝒢 hfst htF
  have ht' : M.InClass (payoffAndFirst fun x y₁ => t (x, y₁)) := ht
  have htW' : ∀ b ∈ M.A, M.agentEU (payoffAndFirst fun x y₁ => t (x, y₁)) b = M.agentEU σ b :=
    htW
  have hLt' : ∀ᵐ p ∂M.ν, L p ≤ M.G (p.1 - (fun x y₁ => t (x, y₁)) p.1 p.2.1) := hLt
  have hint : Integrable (fun p => M.G (p.1 - (fun x y₁ => t (x, y₁)) p.1 p.2.1) *
      M.f p.1 p.2 a') M.ν :=
    SignalModel.aux_r4_G_rule_integrable_of_top hM hU hG ht' ha' (htop a' ha')
  have hfeas : M.IsFeasible (payoffAndFirst fun x y₁ => t (x, y₁)) a' := by
    refine ⟨ht', hint, ?_, ha', fun b hb => ?_⟩
    · rw [htW' a' ha']; linarith [hsb.1.2.2.1]
    · rw [htW' b hb, htW' a' ha']; exact hmax b hb
  have h1 := hsb.2 (fun x y₁ => t (x, y₁)) a' hfeas
  have h2 : M.principalEU σ a' ≤ M.principalEU (payoffAndFirst fun x y₁ => t (x, y₁)) a' := by
    rw [← hLσ]
    refine integral_mono_ae hL hint ?_
    filter_upwards [hLt', hM.support a' ha'] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp hfp.le
  linarith

/-- **`H79-R4-P-conc`, corrected — alternative proposal, flagged** (one extra hypothesis, `htop`; no
`sorry`). Every hypothesis of the reference's `valuable_given_iff_informative_given_of_riskAverse`,
plus `PrincipalTopLight`: the principal's utility `G(x − c)` is integrable at every action. Then,
as in *Remarks:* (4), the additional signal `y₂` has value if and only if it is informative given
`y₁`. The hypothesis `hunique` of the reference is kept so that the statement is the reference's
plus one hypothesis; this proof does not use it. The direction "informative ⇒ valuable" is the
reference's `aux_r4_dominates_of_informativeGiven`. -/
theorem valuable_given_iff_informative_given_of_topLight (s : ℝ → Y₁ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBestGiven s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A)
    (hriskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
      ∀ w, deriv (deriv M.U) w < 0)
    (hprincipalConcave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
      ∀ w, deriv (deriv M.G) w ≤ 0)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos)
    (hdensity : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1)
    (hderivs : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
      HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
      HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b)
    (h21g : M.InFootnote21ClassGiven) (hband : M.StrictlyInsideBandGiven s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A)
    (hU : M.AgentMarginalUtilityNonneg) (hsep : M.AgentChoiceWellSeparatedGiven s a)
    (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) (hreg : M.DiffUnderIntegralAtGiven s a)
    (hzf : M.ZeroFreeAlongActions) (htop : PrincipalTopLight M) :
    (∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a) ↔
      IsInformativeGiven M.A M.ν M.f := by
  have hM := SignalModel.aux_r4_standing hriskAverse hprincipalConcave hdensity hderivs hzf
  exact ⟨fun hdom hni => not_dominates_given_of_noninformativeGiven_of_topLight hM hU hG hsb hni
      htop hdom,
    fun hinf => SignalModel.aux_r4_dominates_of_informativeGiven hM hV hFa h21g hsb hinterior
      hband hG hA hU hsep hquad hquadlb hreg hzf hinf⟩

/-- **`H79-R4-P-conc` with a bounded payoff** (alternative proposal, flagged; no `sorry`): every
hypothesis of the reference plus `|x| ≤ X`, `ν`-a.e. -/
theorem valuable_given_iff_informative_given_of_boundedPayoff (s : ℝ → Y₁ → ℝ) (a : ℝ)
    (hsb : M.IsSecondBestGiven s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffAndFirst s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A)
    (hriskAverse : Differentiable ℝ M.U ∧ Differentiable ℝ (deriv M.U) ∧
      ∀ w, deriv (deriv M.U) w < 0)
    (hprincipalConcave : Differentiable ℝ M.G ∧ Differentiable ℝ (deriv M.G) ∧
      ∀ w, deriv (deriv M.G) w ≤ 0)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos)
    (hdensity : ∀ b ∈ M.A, Integrable (fun p => M.f p.1 p.2 b) M.ν ∧ ∫ p, M.f p.1 p.2 b ∂M.ν = 1)
    (hderivs : ∀ b ∈ M.A, AccPt b (𝓟 M.A) ∧ ∀ x y,
      HasDerivWithinAt (fun b' => M.f x y b') (M.fa x y b) M.A b ∧
      HasDerivWithinAt (fun b' => M.fa x y b') (M.faa x y b) M.A b)
    (h21g : M.InFootnote21ClassGiven) (hband : M.StrictlyInsideBandGiven s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A)
    (hU : M.AgentMarginalUtilityNonneg) (hsep : M.AgentChoiceWellSeparatedGiven s a)
    (hquad : M.AgentChoiceQuadraticGrowthGiven s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBoundGiven s a) (hreg : M.DiffUnderIntegralAtGiven s a)
    (hzf : M.ZeroFreeAlongActions) (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) :
    (∃ (σ : ℝ → Y₁ × Y₂ → ℝ) (a' : ℝ), M.StrictlyParetoDominatesGiven σ a' s a) ↔
      IsInformativeGiven M.A M.ν M.f :=
  valuable_given_iff_informative_given_of_topLight s a hsb hunique hinterior hriskAverse
    hprincipalConcave hV hFa hdensity hderivs h21g hband hG hA hU hsep hquad hquadlb hreg hzf
    (principalTopLight_of_boundedPayoff
      (SignalModel.aux_r4_standing hriskAverse hprincipalConcave hdensity hderivs hzf) hX)

end HolmstromProofs.H79R4
