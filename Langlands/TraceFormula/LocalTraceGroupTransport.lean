import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Change of local coordinates in distribution traces -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [IsMulLeftInvariant ν]
  (μ : Measure H) [IsFiniteMeasureOnCompacts μ] [IsMulLeftInvariant μ]
  (e : G ≃ₜ* H)

/-- Pulling back both the representation and the test function has no effect on the actual
integrated finite-rank endomorphism when the comparison preserves the supplied measures. -/
theorem finiteRankIntegratedAction_pullback_groupIso (he : MeasurePreserving e ν μ)
    (ρ : Representation ℂ H V) (hρ : IsAdmissible ρ)
    (hρ' : IsAdmissible (ρ.comp e.toMonoidHom)) (f : SchwartzBruhat H) :
    Character.finiteRankIntegratedAction ν (ρ.comp e.toMonoidHom) hρ'
      (Hecke.TestFunction.pullback e.toHomeomorph f) =
      Character.finiteRankIntegratedAction μ ρ hρ f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  let i := Hecke.actionIntegrand ρ hρ.1 f x
  have hi : Hecke.actionIntegrand (ρ.comp e.toMonoidHom) hρ'.1
      (Hecke.TestFunction.pullback e.toHomeomorph f) x = i.comp e he.measurable := by
    ext g
    rfl
  change AlgebraicIntegral.integral ν (Hecke.actionIntegrand (ρ.comp e.toMonoidHom) hρ'.1
    (Hecke.TestFunction.pullback e.toHomeomorph f) x) = AlgebraicIntegral.integral μ i
  rw [hi]
  exact AlgebraicIntegral.integral_comp_measurePreserving i e he

/-- Change of local coordinates for an ordinary character. -/
theorem character_pullback_groupIso (he : MeasurePreserving e ν μ)
    (ρ : Representation ℂ H V) (hρ : IsAdmissible ρ)
    (hρ' : IsAdmissible (ρ.comp e.toMonoidHom)) (f : SchwartzBruhat H) :
    Character.distribution ν (ρ.comp e.toMonoidHom) hρ'
      (Hecke.TestFunction.pullback e.toHomeomorph f) = Character.distribution μ ρ hρ f := by
  rw [Character.distribution_apply, Character.distribution_apply,
    finiteRankIntegratedAction_pullback_groupIso ν μ e he ρ hρ hρ' f]

/-- Change of local coordinates for a twisted character on the same coefficient space. -/
theorem twistedDistribution_pullback_groupIso (he : MeasurePreserving e ν μ)
    (ρ : Representation ℂ H V) (hρ : IsAdmissible ρ)
    (hρ' : IsAdmissible (ρ.comp e.toMonoidHom)) (A : Module.End ℂ V) (f : SchwartzBruhat H) :
    BaseChange.twistedDistribution ν (ρ.comp e.toMonoidHom) hρ' A
      (Hecke.TestFunction.pullback e.toHomeomorph f) = BaseChange.twistedDistribution μ ρ hρ A f := by
  rw [BaseChange.twistedDistribution_apply, BaseChange.twistedDistribution_apply,
    finiteRankIntegratedAction_pullback_groupIso ν μ e he ρ hρ hρ' f]

end Langlands.TraceFormula
