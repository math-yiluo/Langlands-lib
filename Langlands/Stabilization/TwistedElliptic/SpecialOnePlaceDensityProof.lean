import Langlands.Stabilization.TwistedElliptic.AdelicTransportModel
import Langlands.Stabilization.TwistedElliptic.AmbientClassComparison
import Langlands.Stabilization.TwistedElliptic.SpecialOnePlaceComparison

/-! # The one-place tube comparison in a realizing rational frame -/

open CategoryTheory

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The given special transports have the required density ratio in rational coordinates. -/
theorem specialOnePlaceDensity : SpecialOnePlaceDensityStatement.{u} := by
  apply specialOnePlaceDensity_of_slices
  · intro F _ _ J h
    let := h.smooth
    let := h.isAffineHom
    exact fun R S => R.ambientClass_card_of_iso S (Iso.refl J)
  · intro F _ _ I G _ _ i T O
    exact O.exists_sliceComparison

end Langlands.Stabilization.TwistedElliptic
