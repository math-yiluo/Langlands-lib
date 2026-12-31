import Langlands.Stabilization.TwistedElliptic.PairExpansion

/-! # Finite support on individual elliptic admissible pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- One system, chosen independently of the test and the averaging measure,
suffices for finite support. With special measure comparison this holds for
every representative system. -/
def PairExpansionFiniteSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ ω : Character G,
    let supported := fun P : Set (AdmissiblePair D) =>
      ∀ (dz : Measure (positiveTwistedCentre θ)) (f : Test G), IsTest hG f →
        (Function.support fun A : P => A.val.term (fixedAverage dz f)).Finite ∧
        Summable fun A : P => A.val.term (fixedAverage dz f)
    (∃ P, IsPairSystem ω P ∧ supported P) ∧
      (SpecialMeasureStatement.{u} → ∀ P, IsPairSystem ω P → supported P)

end Langlands.Stabilization.TwistedElliptic
