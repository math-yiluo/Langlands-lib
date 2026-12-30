import Langlands.TraceFormula.Local.ArthurPositionStatement

/-! # The commutator on the radical in the neutral centralizer -/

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

/-- The radical in the neutral centralizer is the fixed subgroup in the original
radical. On it, displacement by the perturbed Jordan product is a measurable
bijection with Jacobian given by the restricted Lie determinant. -/
def ArthurRadicalJacobianStatement : Prop :=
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
    let K := neutralPoints J.ambient.i
    let U := L.chart.U.subgroupOf K
    let S := LinearMap.ker (LinearMap.id - Lie.targetMapLinear (L.action J.s).hom F)
    (∀ x : L.chart.U, x.val ∈ K ↔ L.chart.adU J.s x = x) ∧
    ∀ᶠ t in 𝓝[offRootWalls R a F X.χ] (1 : Torus F T),
      let y := X.cen t * p
      let B := Lie.targetMapLinear (L.action y).inv F
      let b := L.chart.i (X.cen t * rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u)
      (∀ x : L.chart.U, L.chart.adU y x = x → x = 1) ∧
      ∃ hB : ∀ x ∈ S, B x ∈ S,
        let d := (LocalField.residueNormalizedAbsoluteValue F
          (LinearMap.det ((LinearMap.id : S →ₗ[F] S) - (B.restrict hB : S →ₗ[F] S)))).toNNReal
        0 < d ∧ ∃ e : U ≃ᵐ U, Continuous e ∧
          (∀ n, (e n).val.val = b⁻¹ * n.val.val⁻¹ * b * n.val.val) ∧
          ∀ dn : Measure U, dn.IsHaarMeasure → dn.map e = (d : ℝ≥0∞)⁻¹ • dn

end Langlands.TraceFormula.Local
