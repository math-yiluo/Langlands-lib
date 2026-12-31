import Langlands.TraceFormula.Local.ArthurRadicalJacobianStatement

/-! # Cancellation of the displacement Jacobian in the Arthur limit -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- The change in the square-root discriminant is exactly the displacement
Jacobian on the radical of the semisimple centralizer. -/
def ArthurRadicalDiscriminantStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
    (X : ArthurData θ τ R a T), X.HasAdjointWeights →
    ∀ {p : rationalPoints M} (J : X.A.Jordan p),
    let L := X.A.parabolic X.A.base
    let S := LinearMap.ker (LinearMap.id - Lie.targetMapLinear (L.action J.s).hom F)
    ∀ᶠ t in 𝓝[offRootWalls R a F X.χ] (1 : Torus F T),
      let B := Lie.targetMapLinear (L.action (X.cen t * p)).inv F
      ∃ hB : ∀ x ∈ S, B x ∈ S,
        let D := LocalField.residueNormalizedAbsoluteValue F
          (LinearMap.det ((LinearMap.id : S →ₗ[F] S) - (B.restrict hB : S →ₗ[F] S)))
        0 < D ∧ sqrtDiscriminant θ (X.A.point (X.cen t * J.s)) =
          (D : ℂ) * sqrtDiscriminant θ (X.A.point J.s)

end Langlands.TraceFormula.Local
