import Langlands.TraceFormula.TwistedDiscrete.ShiftedSection
import Langlands.Global.AdelicEisensteinConstantTermStatement

/-! # Transport of the Eisenstein sum and positive right translation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints

set_option autoImplicit false

/-- The character twist on adelic functions transports the actual Eisenstein sum
and the inducing right action after shifting the target parameter. -/
def EisensteinPullbackStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G P Q : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine P.X.left] [IsAffine Q.X.left]
    {p : P ⟶ G} {q : Q ⟶ G} [IsClosedImmersion p.hom.hom.left]
    [IsClosedImmersion q.hom.hom.left] {K L : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact q L)
    (τ : G ≅ G) (e : Q ≅ P), e.hom ≫ p = q ≫ τ.inv →
    (∀ g ∈ L, AdelicGroupPoints.map F G G τ.inv g ∈ K) →
    ∀ (χ : AdelicGroupPoints F G →* Circle) (ν : RealCharacterParameter F Q)
      (lam : ComplexCharacterParameter F P) (v : AdelicGroupPoints F G → ℂ),
    let a := AdelicGroupPoints.map F G G τ.inv
    let lamQ := parameterRestrict e.hom lam + imaginaryParameter F Q ν
    let T := shiftedSection hL τ χ ν
    (∀ g, ‖T v g‖ = ‖v (a g)‖) ∧
    hL.parameterTwist (T v) lamQ = packetPullback τ χ (hK.parameterTwist v lam) ∧
    (∀ y, hL.parameterRightAction lamQ y (T v) =
      (χ (a y) : ℂ) • T (hK.parameterRightAction lam (a y) v)) ∧
    ((∀ x ∈ rationalSubgroup F G, χ x = 1) →
      (∀ x ∈ rationalSubgroup F P, ∀ g, v (AdelicGroupPoints.map F P G p x * g) = v g) →
      (∀ x ∈ rationalSubgroup F Q, ∀ g,
        T v (AdelicGroupPoints.map F Q G q x * g) = T v g) ∧
      (∀ g, Summable (hL.eisensteinTerm (T v) lamQ g) ↔
        Summable (hK.eisensteinTerm v lam (a g))) ∧
      hL.eisensteinSeries (T v) lamQ = packetPullback τ χ (hK.eisensteinSeries v lam))

end Langlands.TraceFormula.TwistedDiscrete
