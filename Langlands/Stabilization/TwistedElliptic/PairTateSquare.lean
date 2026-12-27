import Langlands.Stabilization.TwistedElliptic.DegreeOneSquare
import Langlands.Stabilization.TwistedElliptic.PairTateNatural
import Langlands.Stabilization.TwistedElliptic.PairTateCover
import Langlands.GroupScheme.CentralIsogeny.TorusRestriction
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection

/-! # The degree-one comparison from geometric cocharacter data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass Elliptic Elliptic.AdelicLocalization

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

namespace TorusResolution

/-- Finiteness of the derived cover gives injectivity on geometric cocharacters. -/
theorem cocharacterMap_r_injective : Function.Injective (cocharacterMap R.r) := by
  let e : R.Tsc ⟶ R.T := Additive.ofMul R.r
  let B := CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
  have : IsFinite R.πG.hom.hom.left := R.coverG.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion R.dG.hom.hom.left := R.coverG.isDerivedSubgroup.1
  have : IsFinite (R.πG ≫ R.dG).hom.hom.left := by
    change IsFinite (R.πG.hom.hom.left ≫ R.dG.hom.hom.left)
    infer_instance
  have : IsFinite (CommGroupScheme.groupHom (B.map e)).hom.hom.left := by
    exact MorphismProperty.of_isPullback
      (baseChange_map_isPullback (algebraBaseMap F (AlgebraicClosure F)) R.r).flip
      (isFinite_torusRestriction R.maxTsc.2.1 R.maxT.2.1 (R.πG ≫ R.dG) e R.r_spec.symm)
  exact cocharacterMapInt_injective_of_isFinite (B.map e)

/-- The resolution remains a complex on geometric cocharacters. -/
theorem cocharacterMap_complex (x : Adelic.X R.Ssc) :
    cocharacterMap (R.r ≫ R.v) (cocharacterMap R.f x) = 0 := by
  let B := CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
  let a : R.Ssc ⟶ R.Tsc := Additive.ofMul R.f
  let b : R.Tsc ⟶ R.V := Additive.ofMul (R.r ≫ R.v)
  have hz : a ≫ b = 0 := by
    change R.f ≫ R.r ≫ R.v = 0
    apply Grp.hom_ext
    have hc := R.complex _ (𝟙 R.Ssc.toGrp.X)
    rw [Category.id_comp] at hc
    exact hc
  change (x ≫ B.map a) ≫ B.map b = 0
  rw [Category.assoc, ← Functor.map_comp, hz, Functor.map_zero, Limits.comp_zero]

end TorusResolution

namespace RelativeCentre

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic

attribute [local instance] connectedComponent_normal

variable {W : Type u} [Group W] [TopologicalSpace W] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  (A : GlobalData F D)

/-- Integral cokernel presentations and a rational lifting condition
for the invariant kernel of the second row of cocharacters. -/
structure LatticeSquare where
  ambient : LatticePresentation R.r A.G.ρ
  pair : LatticePresentation (R.r ≫ R.v) (relative A).toRepresentation
  commutes : ∀ x, pair.proj (cocharacterMap R.v x) = difference A (ambient.proj x)
  lift : ∀ s, (∀ σ, geometricAction F R.Tsc σ s = s) → cocharacterMap (R.r ≫ R.v) s = 0 →
    ∃ n : ℕ, n ≠ 0 ∧ ∃ y, cocharacterMap R.f y = n • s

variable {R A} (B : LatticeSquare R A)

/-- Construct the comparison on adelic classes from the integral square. -/
def LatticeSquare.degreeOne : DegreeOneSquare A R where
  ambient := B.ambient.torsionEquiv R.maxTsc.1 R.maxT.1 R.cocharacterMap_r_injective
  pair := B.pair.toTorsion R.maxTsc.1 R.torusV
  commutes z := LatticePresentation.toTorsion_post R.maxTsc.1 R.maxT.1 R.torusV
    B.ambient B.pair (difference A) B.commutes z
  pair_zero z := LatticePresentation.toTorsion_eq_one_iff_cover
    (i := R.f) (f := R.r ≫ R.v) ⟨R.cocharacterMap_complex, B.lift⟩ R.coverToPair
    (fun _ => rfl) R.maxSsc.1 R.maxTsc.1 R.torusV B.pair (R.ambientToPair.onH0 z)

/-- Comparison of the degree-one cokernel with the image on central components. -/
def LatticeSquare.comparison (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual) :
    (CentralDifference.projection D).range ≃ R.DegreeOneCokernel :=
  degreeOneComparison hL hT B.degreeOne

end RelativeCentre

end Langlands.Stabilization.TwistedElliptic
