import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex
import Langlands.Stabilization.TwistedElliptic.KernelFixed

/-! # The adelic index and Galois-fixed classes of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic KernelLevel CentralSequence

universe u

/-- The map on Galois-fixed geometric adelic classes. -/
def Adelic.fixedClassMap {F : Type u} [Field F] [NumberField F]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp) :
    fixedClasses S →* fixedClasses T :=
  ((classMap f).comp (fixedClasses S).subtype).codRestrict (fixedClasses T) fun x σ => by
    change classAction T σ (classMap f x.val) = classMap f x.val
    rw [← classMap_action, x.property σ]

/-- The discrepancy between the adelic and invariant class indices is given
by the three localization kernels and the rational lifting index. -/
def TorusFixedClassIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {K B H : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B.toGrp) (π : B.toGrp ⟶ H.toGrp),
    IsTorus K.toGrp → IsTorus B.toGrp → IsTorus H.toGrp → CentralSequence k π →
    adelicIndex π * Nat.card (ShaOne K.toGrp) * Nat.card (ShaOne H.toGrp) =
      liftingIndex π * Nat.card (ShaOne B.toGrp) * (fixedClassMap π).range.index

end Langlands.Stabilization.TwistedElliptic
