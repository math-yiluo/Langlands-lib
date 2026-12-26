import Langlands.TraceFormula.Local.ArthurWeighted

/-! # General position for central perturbations in a twisted Levi -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy.SimultaneousTransfer GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus eval)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- Compatibility of split coordinates with the adjoint action. The operators `π α`
read off the nonzero restricted weights. They detect every direction transverse to
`Lie M`. On a weight the central parameter acts by its character, and on `Lie M`
it acts trivially. -/
def ArthurData.HasAdjointWeights
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
    (X : ArthurData θ τ R a T) : Prop :=
  let P := X.A.parabolic X.A.base
  let i := Lie.targetMapLinear (P.levi ≫ P.incl) F
  let S := (restrictedRoots a R).erase 0
  (∀ α ∈ S, X.χ α ≠ 0) ∧
  (∀ p t y, adjointDifferential θ (X.A.point (X.cen t * p)) (i y) =
    i (adjointDifferential τ p y)) ∧
  ∃ π : a → Module.End F (Additive (lieKernel G F)),
    (∀ x, (∀ α ∈ S, π α x = 0) → x ∈ LinearMap.range i) ∧
    ∀ α ∈ S, ∀ p t x, π α (adjointDifferential θ (X.A.point (X.cen t * p)) x) =
      (eval (X.χ α) t : F) • adjointDifferential θ (X.A.point p) (π α x)

/-- For each twisted Levi point, near the identity off the restricted root walls,
the connected centralizer of its perturbation coincides, as a subgroup functor,
with the image of its original connected Levi centralizer. -/
def ArthurPositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
    (X : ArthurData θ τ R a T), X.HasAdjointWeights →
    ∀ p : rationalPoints M, Nonempty (PointCentralizer τ p) ∧
    ∀ᶠ t in 𝓝[offRootWalls R a F X.χ] (1 : Torus F T),
      Nonempty (PointCentralizer θ (X.A.point (X.cen t * p))) ∧
      ∀ (B : PointCentralizer τ p) (C : PointCentralizer θ (X.A.point (X.cen t * p))),
        X.A.EquisingularAt C ∧
        SubgroupFunctor.range (identityComponentι C.Z ≫ C.i) =
          SubgroupFunctor.range (identityComponentι B.Z ≫ B.i ≫
            (X.A.parabolic X.A.base).levi ≫ (X.A.parabolic X.A.base).incl)

end Langlands.TraceFormula.Local
