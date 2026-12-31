import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex

/-! # Character restriction and rational lifting in a central extension -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme CentralSequence

universe u

/-- The two rational indices in the central Tamagawa formula are finite. The lifting
index counts the locally trivial classes for the kernel that die in the middle group. -/
def CentralRationalIndicesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H), CentralSequence k π →
    IsConnectedReductive K.toGrp → IsConnectedReductive B → IsConnectedReductive H →
    0 < characterIndex k ∧ 0 < liftingIndex π ∧
      liftingIndex π = Nat.card {c : ShaOne K.toGrp // GaloisH1.map k c.val = GaloisH1.neutral B}

end Langlands.Stabilization.TwistedElliptic
