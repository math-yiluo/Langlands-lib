import Langlands.Global.AdelicEisensteinRightTranslation
import Langlands.Global.AdelicParabolicSpectrum

/-! # Pullback of a section with a shift of imaginary parameter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))}

/-- Pull a function back by the inverse automorphism, evaluating the character
at the same point as the original function. -/
def packetPullback (τ : G ≅ G) (χ : AdelicGroupPoints F G →* Circle) :
    (AdelicGroupPoints F G → ℂ) →ₗ[ℂ] (AdelicGroupPoints F G → ℂ) where
  toFun v g := (χ (AdelicGroupPoints.map F G G τ.inv g) : ℂ) *
    v (AdelicGroupPoints.map F G G τ.inv g)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- Untwist the transported section by the part of its character carried
by the new spectral parameter. -/
def shiftedSection [IsAffine G.X.left] [IsAffine Q.X.left]
    {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {L : Subgroup (AdelicGroupPoints F G)}
    (hL : IsIwasawaCompact q L) (τ : G ≅ G) (χ : AdelicGroupPoints F G →* Circle)
    (ν : RealCharacterParameter F Q) :
    (AdelicGroupPoints F G → ℂ) →ₗ[ℂ] (AdelicGroupPoints F G → ℂ) :=
  (hL.parameterTwistEquiv (imaginaryParameter F Q ν)).symm.toLinearMap.comp (packetPullback τ χ)

end Langlands.TraceFormula.TwistedDiscrete
