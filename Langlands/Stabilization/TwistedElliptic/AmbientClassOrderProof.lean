import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaSteps
import Langlands.Stabilization.TwistedElliptic.AmbientClassComparison
import Langlands.Stabilization.TwistedElliptic.AmbientClassFiniteProof

/-! # Order of the ambient abelianized class group -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The ambient abelianized class group is finite and its order is independent
of the torus resolution of the identity. -/
theorem ambientClassOrder : AmbientClassOrderStatement.{u} := by
  intro F _ _ G hG
  let _ := hG.smooth
  let _ := hG.isAffineHom
  exact fun R => ⟨ambientClassFinite hG (𝟙 G) R,
    fun S => TorusResolution.ambientClass_card_of_iso R S (Iso.refl G)⟩

end Langlands.Stabilization.TwistedElliptic
