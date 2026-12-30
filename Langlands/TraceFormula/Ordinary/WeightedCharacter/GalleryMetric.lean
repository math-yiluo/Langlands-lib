import Langlands.GroupScheme.Rational.RelativeRealCorootStatements
import Langlands.Global.GMFamilyFieldDescent

/-! # Restriction of the Weyl invariant metric to a split torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.GMFamily

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- The given metric on the cocharacters of a split torus is induced by a
Weyl invariant metric on a maximal split torus through which it factors. -/
def GalleryMetric {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] {A : CommGroupScheme (Spec (CommRingCat.of F))} (j : A.toGrp ⟶ H)
    {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℝ B] (e : V A ≃ₗ[ℝ] B) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ H)
    (hi : IsMaximalSplitTorus i) (f : A ⟶ T) (C : LinearMap.BilinForm ℝ (V T)),
    letI := hi.isSplitSubtorus.mono
    CommGroupScheme.groupHom f ≫ i = j ∧ IsWeylInvariantCocharacterInnerProduct i C ∧
    ∀ x y, C (cocharacterMapReal f x) (cocharacterMapReal f y) = ⟪e x, e y⟫

/-- If the relative roots of the torus are on one line, a direction
annihilating all restricted rational characters belongs to that line. -/
def GalleryMetricStatement : Prop :=
  ∀ {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom], IsConnectedReductive H →
    ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (j : A.toGrp ⟶ H), IsSplitTorus A.toGrp →
    ∀ {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
      (e : V A ≃ₗ[ℝ] B) (v : B), GalleryMetric j e →
    (∀ α ∈ relativeRoots j, ∃ t : ℝ, rootVectorIn e α = t • v) →
    ∀ z : V A, (∀ χ : rationalCharacters H, eval A (torusCharacterRestrict j χ) z = 0) →
      ∃ t : ℝ, e z = t • v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
