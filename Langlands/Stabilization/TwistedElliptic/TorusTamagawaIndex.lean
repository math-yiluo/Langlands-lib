import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex

/-! # The Tamagawa index formula for an exact sequence of tori -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme CentralSequence

universe u

/-- The central Tamagawa index formula when the middle and quotient groups
are tori. In particular the adelic image together with the rational points
has finite index. -/
def TorusTamagawaIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H), IsTorus K.toGrp → IsTorus B → IsTorus H →
    CentralSequence k π →
    ∀ (hK : IsConnectedReductive K.toGrp) (hB : IsConnectedReductive B)
      (hH : IsConnectedReductive H) (x y z : ℝ),
      0 < x → 0 < y → 0 < z →
      HasConnectedOrder hK x → HasConnectedOrder hB y → HasConnectedOrder hH z →
      0 < characterIndex k ∧ 0 < liftingIndex π ∧ 0 < adelicIndex π ∧
        x * z * liftingIndex π = y * characterIndex k * adelicIndex π

end Langlands.Stabilization.TwistedElliptic
