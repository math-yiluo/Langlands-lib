import Langlands.TraceFormula.Local.ArthurPositionStatement

/-! # Root differences in a central perturbation of a twisted semisimple point -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy.SimultaneousTransfer GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus eval)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- The discriminant on a central perturbation off the walls has one root
difference for each fixed direction transverse to the Levi, with a list of
roots independent of the perturbation parameter. -/
def ArthurRootFactorsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
    (X : ArthurData θ τ R a T), X.HasAdjointWeights →
    ∀ (s : rationalPoints M), SemisimpleModel θ (X.A.point s) →
    ∃ (n : ℕ) (α : Fin n → ↥((restrictedRoots a R).erase 0)),
      n + Module.finrank F (LinearMap.ker (LinearMap.id - adjointDifferential τ s)) =
        Module.finrank F (LinearMap.ker (LinearMap.id - adjointDifferential θ (X.A.point s))) ∧
      ∀ᶠ t in 𝓝[offRootWalls R a F X.χ] (1 : Torus F T),
        sqrtDiscriminant θ (X.A.point (X.cen t * s)) =
          (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (∏ k, (1 - (eval (X.χ (α k)) t : F)))) : ℂ) *
              sqrtDiscriminant θ (X.A.point s)

end Langlands.TraceFormula.Local
