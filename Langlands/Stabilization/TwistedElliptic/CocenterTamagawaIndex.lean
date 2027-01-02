import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex
import Langlands.GroupScheme.ZExtension

/-! # The central index formula when the quotient has simply connected derived group -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme CentralSequence

universe u

/-- The central index formula in the case reducible to the sequence of cocenters. -/
def CocenterTamagawaIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H), IsTorus K.toGrp → CentralSequence k π →
    HasSimplyConnectedDerivedGroup H →
    ∀ (hK : IsConnectedReductive K.toGrp) (hB : IsConnectedReductive B)
      (hH : IsConnectedReductive H) (x y z : ℝ),
      0 < x → 0 < y → 0 < z →
      HasConnectedOrder hK x → HasConnectedOrder hB y → HasConnectedOrder hH z →
      0 < characterIndex k ∧ 0 < liftingIndex π ∧ 0 < adelicIndex π ∧
        x * z * liftingIndex π = y * characterIndex k * adelicIndex π

end Langlands.Stabilization.TwistedElliptic
