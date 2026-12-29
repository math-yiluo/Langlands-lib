import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryDistance
import Langlands.Global.GMFamilyFieldDescent

/-! # Integral representatives for the Euclidean chambers of a split torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical RealInnerProductSpace
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.GMFamily

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- A regular point in the chamber whose signs on the actual torus roots are
realized by the integral cocharacter. -/
def RealizesChamber {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {A : CommGroupScheme (Spec (CommRingCat.of F))} (i : A.toGrp ⟶ G)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (e : V A ≃ₗ[ℝ] a) (P : Finset E)
    (ν : cocharacterLattice A) : Prop :=
  ∃ x : a, IsRegular R a x.val ∧ P = posSet R x.val ∧
    ∀ α ∈ relativeRoots i, SignType.sign (latticePairing A α ν) =
      SignType.sign ⟪rootVectorIn e α, x⟫

/-- When the actual roots are the nonzero restrictions, the chambers have
integral representatives with a common centralizer and both sign tests. -/
def GalleryRealizationStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (i : A.toGrp ⟶ G)
    (hA : IsSplitTorus A.toGrp)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (e : V A ≃ₗ[ℝ] a), IsRootSet R →
    (R.image (restrictedRoot a)).erase 0 = actualRootVectors i hA e →
    ∃ ν : Finset E → cocharacterLattice A, GallerySigns i R a ν ∧
      ∀ P ∈ parabolics R a, RealizesChamber i R a e P (ν P) ∧ IsGenericCocharacter i (ν P) ∧
        Dynamic.centralizer (CommGroupScheme.groupHom (ν P) ≫ i) = torusCentralizer i

end Langlands.TraceFormula.Ordinary.WeightedCharacter
