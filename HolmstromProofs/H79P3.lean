/-
Holmström (1979), "Moral Hazard and Observability", *Proposition 3.*, p. 84 — item `H79-P3` of the
reference ledger (`ledger/paper-reference/Holmstrom1979.md` in `formal-economics`).

The reference states `Papers.Holmstrom1979.SignalModel.valuable_iff_informative`
(`Papers/Holmstrom1979/ValueOfInformation.lean`) and proves it, except for one `sorry`, in the
helper `aux_gen_ce_integrable_residual_unconfined` (`Papers/Holmstrom1979/CertaintyEquivalentRule.lean`).
This file does not edit the reference.

Where the `sorry` sits. The hard direction is "noninformative ⇒ no strictly dominating contract".
Given a dominating `(σ, a')`, the reference builds the certainty-equivalent rule `t` on the payoff
alone (`aux_gen_ce_rule`): it gives the agent the same expected utility at every action and the
principal at least as much, pointwise (`aux_gen_ce_principal`). `(t, a')` would then contradict the
second best, *provided* the principal's utility under `t` is integrable at `a'`. That holds at once
when `G(x − c) f(·, a')` is integrable (`aux_gen_G_rule_integrable_of_top`). The `sorry` is the last
branch of the case split on the opposite, heavy-tailed situation.

Contents:

* `PrincipalTopLight` — the principal's utility of the whole payoff net of the minimum share,
  `G(x − c)`, is integrable at every action (a light upper tail).
* `principalTopLight_of_boundedPayoff` — proved: a bounded payoff gives it.
* `not_dominates_of_noninformative_of_topLight` — proved: under it, a noninformative signal has
  no value.
* `valuable_iff_informative_of_topLight` — **alternative proposal, flagged**: *Proposition 3.*
  with every hypothesis of the reference plus `PrincipalTopLight`; proved, no `sorry`.
* `valuable_iff_informative_of_boundedPayoff` — the same with a bounded payoff instead.
-/
import Papers.Holmstrom1979.ValueOfInformation

open MeasureTheory Set Filter Topology

namespace HolmstromProofs.H79P3

open Papers.Holmstrom1979

variable {Y : Type*} [MeasurableSpace Y] (M : SignalModel Y)

/-- The principal's utility of the whole payoff net of the minimum share, `G(x − c)`, is
`ν`-integrable against `f(·, ·, b)` at every action `b ∈ A`: a light upper tail of the payoff. -/
def PrincipalTopLight : Prop :=
  ∀ b ∈ M.A, Integrable (fun p : ℝ × Y => M.G (p.1 - M.c) * M.f p.1 p.2 b) M.ν

variable {M}

/-- A bounded payoff (`|x| ≤ X`, `ν`-a.e.) gives `PrincipalTopLight`. -/
theorem principalTopLight_of_boundedPayoff (hM : M.Standing)
    (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) : PrincipalTopLight M := by
  obtain ⟨X, hX⟩ := hX
  intro b hb
  have hGc : Continuous M.G := hM.principal_concave.1.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-X - M.c) (X - M.c))).exists_bound_of_continuousOn
    hGc.continuousOn
  refine Integrable.bdd_mul (c := C) (hM.density b hb).1
    (hGc.measurable.comp (measurable_fst.sub_const M.c)).aestronglyMeasurable ?_
  filter_upwards [hX] with p hp
  apply hC
  rw [abs_le] at hp
  constructor <;> linarith [hp.1, hp.2]

/-- Under `PrincipalTopLight`, a noninformative signal has no value: no contract strictly Pareto
dominates the second best. This is the reference's `aux_gen_not_dominates_of_noninformative` with
its integrability step taken from the light tail instead of the case split that ends in `sorry`. -/
theorem not_dominates_of_noninformative_of_topLight (hM : M.Standing)
    (hU : M.AgentMarginalUtilityNonneg) (hG : M.PrincipalMarginalUtilityPos)
    {s : ℝ → ℝ} {a : ℝ} (hsb : M.IsSecondBest s a) (hni : IsNoninformative M.A M.ν M.f)
    (htop : PrincipalTopLight M) :
    ¬ ∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a := by
  rintro ⟨σ, a', hdom⟩
  obtain ⟨hσ, hσG, ⟨ha', hmax⟩, hP, hW⟩ := hdom
  obtain ⟨𝒢, h𝒢, hfst, hρ, hκ⟩ := SignalModel.aux_gen_sigma_algebra hM ha'
  obtain ⟨t, ht, htW, htF⟩ := SignalModel.aux_gen_ce_rule hM hU hσ ha' h𝒢 hfst hρ (hκ hni)
  obtain ⟨L, hL, hLt, hLσ⟩ := SignalModel.aux_gen_ce_principal hM hU hG hσ ha' hσG h𝒢 hfst htF
  have hint := SignalModel.aux_gen_G_rule_integrable_of_top hM hU hG ht ha' (htop a' ha')
  have hfeas : M.IsFeasible (payoffOnly t) a' := by
    refine ⟨ht, hint, ?_, ha', fun b hb => ?_⟩
    · rw [htW a' ha']; linarith [hsb.1.2.2.1]
    · rw [htW b hb, htW a' ha']; exact hmax b hb
  have h1 := hsb.2 t a' hfeas
  have h2 : M.principalEU σ a' ≤ M.principalEU (payoffOnly t) a' := by
    rw [← hLσ]
    refine integral_mono_ae hL hint ?_
    filter_upwards [hLt, hM.support a' ha'] with p hp hfp
    exact mul_le_mul_of_nonneg_right hp hfp.le
  linarith

/-- **`H79-P3`, corrected — alternative proposal, flagged** (one extra hypothesis, `htop`; no
`sorry`). Every hypothesis of the reference's `valuable_iff_informative`, plus
`PrincipalTopLight`: the principal's utility `G(x − c)` is integrable at every action. Then, as in
*Proposition 3.*, the signal has value if and only if it is informative.

The hypotheses `hFa'` and `hunique` of the reference are kept so that the statement is the
reference's plus one hypothesis; this proof does not use them. The direction "informative ⇒
valuable" is the reference's `aux_gen_dominates_of_informative`. -/
theorem valuable_iff_informative_of_topLight (hM : M.Standing) (hV : M.MarginalDisutilityPos)
    (hFa : M.FaNonpos) (_hFa' : M.FaNegSomewhere) (h21 : M.InFootnote21Class)
    (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (_hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A)
    (hU : M.AgentMarginalUtilityNonneg) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a) (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (htop : PrincipalTopLight M) :
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) ↔
      IsInformative M.A M.ν M.f :=
  ⟨fun hdom hni => not_dominates_of_noninformative_of_topLight hM hU hG hsb hni htop hdom,
    fun hinf => SignalModel.aux_gen_dominates_of_informative hM hV hFa h21 hsb hinterior hband hG
      hA hU hsep hquad hquadlb hreg hzf hinf⟩

/-- **`H79-P3` with a bounded payoff** (alternative proposal, flagged; no `sorry`): every hypothesis
of the reference plus `|x| ≤ X`, `ν`-a.e. -/
theorem valuable_iff_informative_of_boundedPayoff (hM : M.Standing)
    (hV : M.MarginalDisutilityPos) (hFa : M.FaNonpos) (hFa' : M.FaNegSomewhere)
    (h21 : M.InFootnote21Class) (s : ℝ → ℝ) (a : ℝ) (hsb : M.IsSecondBest s a)
    (hunique : ∀ b, Rubinstein.Lecture03.IsArgmax (M.agentEU (payoffOnly s)) M.A b → b = a)
    (hinterior : a ∈ interior M.A) (hband : M.StrictlyInsideBand s)
    (hG : M.PrincipalMarginalUtilityPos) (hA : IsPreconnected M.A)
    (hU : M.AgentMarginalUtilityNonneg) (hsep : M.AgentChoiceWellSeparated s a)
    (hquad : M.AgentChoiceQuadraticGrowth s a)
    (hquadlb : M.AgentChoiceQuadraticLowerBound s a) (hreg : M.DiffUnderIntegralAt s a)
    (hzf : M.ZeroFreeAlongActions) (hX : ∃ X : ℝ, ∀ᵐ p ∂M.ν, |p.1| ≤ X) :
    (∃ (σ : ℝ → Y → ℝ) (a' : ℝ), M.StrictlyParetoDominates σ a' s a) ↔
      IsInformative M.A M.ν M.f :=
  valuable_iff_informative_of_topLight hM hV hFa hFa' h21 s a hsb hunique hinterior hband hG hA hU
    hsep hquad hquadlb hreg hzf (principalTopLight_of_boundedPayoff hM hX)

end HolmstromProofs.H79P3
