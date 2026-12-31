import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.Stabilization.TwistedElliptic.ConeFiniteness
import Langlands.GroupScheme.Rational.Characters
import Langlands.ClassFieldTheory.Local.Cohomology

/-! # Degree-two duality for adelic classes of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic CoeffComplex ClassFieldTheory.Local

universe u

/-- Functoriality on the complex with adelic classes in degree minus two. -/
def Adelic.classTwoMap {F : Type u} [Field F] [NumberField F]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp) :
    (degreeTwo (classAction S)).Map (degreeTwo (classAction T)) where
  a := classMap f
  b := 1
  c := 1
  actA := classMap_action f
  actB _ _ := rfl
  actC _ _ := rfl
  squareF _ := rfl
  squareG _ := rfl

/-- Degree-two cohomology of torus adelic classes is naturally dual to the
group of rational characters with values of the pairing in `ℚ/ℤ`. -/
def TorusClassTwoDualityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F],
  ∃ e : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
      Additive (H2 (classAction T)) ≃+ (rationalCharacters T.toGrp →+ RationalModIntegers),
    ∀ (S T : CommGroupScheme (Spec (CommRingCat.of F)))
      (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp) (f : S.toGrp ⟶ T.toGrp)
      (x : H2 (classAction S)) (χ : rationalCharacters T.toGrp),
      e T hT (.ofMul ((classTwoMap f).onH0 x)) χ =
        e S hS (.ofMul x) (characterRestrict f χ)

end Langlands.Stabilization.TwistedElliptic
