import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex
import Langlands.Stabilization.TwistedElliptic.CovolumeIso
import Langlands.GroupScheme.Torus.Induced

/-! # Central lifting through an induced torus -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints

universe u

/-- A central extension by an induced torus lifts rational and adelic points,
and the projection induces a bijection on localization kernels. -/
def InducedCentralLiftingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H), IsInducedTorus K → CentralSequence k π →
    IsConnectedReductive B → IsConnectedReductive H →
    Function.Surjective (AdelicGroupPoints.map F B H π) ∧
    (rationalSubgroup F B).map (AdelicGroupPoints.map F B H π).toMonoidHom =
      rationalSubgroup F H ∧
    Function.Bijective (CovolumeIso.shaMap π)

end Langlands.Stabilization.TwistedElliptic
