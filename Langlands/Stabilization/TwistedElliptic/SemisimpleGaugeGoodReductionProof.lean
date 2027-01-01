import Langlands.Stabilization.TwistedElliptic.GaugeIntegralSlices
import Langlands.GroupScheme.IntegralModel.ArithmeticSemisimpleFibres

/-! # Good reduction of a rational gauge on a semisimple group -/

open AlgebraicGeometry CategoryTheory Filter

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global TraceDensity
open IntegralModel.ArithmeticSpreading IntegralModelCompletions

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The rationally normalized local volume is a normalized semisimple
special-fibre point count at all but finitely many places. -/
theorem semisimpleGaugeGoodReduction : SemisimpleGaugeGoodReductionStatement.{u} := by
  intro F _ _ G d a hG
  have := hG.isConnectedReductive.isAffineHom
  have := hG.isConnectedReductive.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let D := reductiveModelData F genericReductivitySpreading G hG.isConnectedReductive
  have hout : ∀ᶠ v in cofinite, v ∉ D.places :=
    eventually_cofinite.mpr (D.places.finite_toSet.subset fun _ h => not_not.mp h)
  filter_upwards [D.eventually_semisimple hG,
    eventually_integral_slices D.places D.model a.compact a.nhds,
    a.eventually_localFactor_of_model D.places D.model D.reductive.smooth,
    hout] with v hs hu hm h
  obtain ⟨hd, he⟩ := hm h (hu h)
  exact ⟨IsLocalRing.ResidueField (v.adicCompletionIntegers F), inferInstance, inferInstance,
    (model F D.places ⟨v,h⟩ D.model).specialFibre, inferInstance, hs h, hd,
    CompletionResidue.card_adicResidueField F v, he⟩

end Langlands.Stabilization.TwistedElliptic
