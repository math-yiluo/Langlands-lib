import Langlands.TraceFormula.Local.ArthurRadicalJacobianStatement
import Langlands.GroupScheme.Unipotent.NilpotentExpLog
import Langlands.Endoscopy.Weighted.RaoExponential

/-! # Filtered exponential coordinates for the middle radical -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- Exponential coordinates for the fixed radical with a uniform bound on
the filtration length, allowing the filtration to vary with the action. -/
def ArthurRadicalChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} (L : LeviCoordinates θ τ) (s : rationalPoints M)
    (C : PointCentralizer θ (L.chart.j s)),
    let K := neutralPoints C.i
    let U := L.chart.U.subgroupOf K
    let S := LinearMap.ker (LinearMap.id - Lie.targetMapLinear (L.action s).hom F)
    letI : MeasurableSpace F := borel F
    ∃ (d N : ℕ) (e : (Fin d → F) ≃ₗ[F] S) (E : (Fin d → F) ≃ₜ U),
      let i := Lie.targetMapLinear (L.radical ≫ L.incl) F ∘ₗ S.subtype ∘ₗ e.toLinearMap
      E 0 = 1 ∧ (∀ x, E (-x) = (E x)⁻¹) ∧
      (∀ dx : Measure (Fin d → F), dx.IsAddHaarMeasure → (dx.map E).IsHaarMeasure) ∧
      (∀ n (ρ : MatrixRepresentation G (Fin n)) x, (ρ.kernelDifferential F (i x)) ^ n = 0 ∧
        (ρ.rationalMatrix (E x).val.val : Matrix (Fin n) (Fin n) F) =
          Unipotent.uexp F n (ρ.kernelDifferential F (i x))) ∧
      ∀ (y : rationalPoints M) (b : rationalPoints G),
        L.chart.j y = (rationalTwist θ).left b (L.chart.j s) →
        (rationalTwist θ).ad (L.chart.j s) b = b →
        ∃ (B : Module.End F (Fin d → F)) (W : ℕ → Submodule F (Fin d → F)),
          (∀ x, (e (B x)).val = Lie.targetMapLinear (L.action y).inv F (e x).val) ∧
          (∀ x, (E (B x)).val.val = b⁻¹ * (E x).val.val * b) ∧
          W 0 = ⊤ ∧ W N = ⊥ ∧ Antitone W ∧ (∀ k, ∀ w ∈ W k, B w ∈ W k) ∧
          ∀ k x y z t, z ∈ W k → t ∈ W k →
            E.symm (E (x + z) * E (y + t)) - E.symm (E x * E y) - (z + t) ∈ W (k + 1)

end Langlands.TraceFormula.Local
