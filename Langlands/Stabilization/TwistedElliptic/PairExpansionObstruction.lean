import Langlands.Stabilization.TwistedElliptic.PairExpansion

/-! # A support obstruction to the elliptic pair expansion -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

/-- A positive elliptic trace with every individual special term zero.
Both kinds of measures and a representative system exist for this example. -/
def PairExpansionObstructionStatement : Prop :=
  (∃ (G : GroupScheme (Spec (CommRingCat.of ℚ))) (hG : IsConnectedReductive G)
      (θ : G ≅ G) (L : QuasiSplitChart ℚ) (D : TwistedInnerForm θ L)
      (M : EllipticMeasures hG θ) (Γ : Set (EllipticPoint hG θ)) (f : Test G),
    IsQuasiSemisimple θ 1 ∧ SplitRegular θ ∧ IsElliptic hG θ 1 ∧
    IsGamma hG θ Γ ∧ TrivialOnRational (1 : Character G) ∧ IsTest hG f ∧
    Nonempty (StableMeasures hG θ) ∧ (∃ P : Set (AdmissiblePair D), IsPairSystem 1 P) ∧
    0 < (M.ellipticTrace Γ 1 f).re ∧
    (∀ (dz : Measure (positiveTwistedCentre θ)) (A : AdmissiblePair D),
      A.term (fixedAverage dz f) = 0) ∧
    (∀ P : Set (AdmissiblePair D), IsPairSystem 1 P →
      (Summable fun A : P => A.val.term (fixedAverage M.dz f)) ∧
      ∀ N : StableMeasures hG θ,
        M.ellipticTrace Γ 1 f ≠
          (M.twistedTau N : ℂ) * ∑' A : P, A.val.term (fixedAverage M.dz f))) ∧
  ¬ PairExpansionStatement.{0}

end Langlands.Stabilization.TwistedElliptic
