import Langlands.Stabilization.TwistedElliptic.TateBijective

/-! # Normalized global Tate–Nakayama for anisotropic tori -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The finite cocharacter coinvariants of an anisotropic torus identify uniquely with
first cohomology of the adelic classes via the fundamental-class formula. -/
theorem geometricCharacter : GeometricCharacterStatement.{u} := by
  intro F _ _ U hT hA
  exact Adelic.tate U hT hA

end Langlands.Stabilization.TwistedElliptic
