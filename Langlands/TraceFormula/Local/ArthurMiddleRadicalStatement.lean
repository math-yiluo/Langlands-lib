import Langlands.TraceFormula.Local.ArthurMiddleLeviStatement
import Langlands.TraceFormula.Local.ArthurMiddleMeasureStatement

/-! # Radical coordinates in the twisted middle integral -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported ENNReal

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace

universe u

/-- In the neutral ambient centralizer the radical for the middle integral
is the intersection with the original radical. Its Haar measure times a
compact density maps to the prescribed middle quotient measure. -/
def ArthurMiddleRadicalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} (L : LeviCoordinates θ τ) {s : rationalPoints M}
    (A : SemisimpleModel τ s) (B : SemisimpleModel θ (L.chart.j s))
    (j : identityComponent A.Z ⟶ identityComponent B.Z),
    j ≫ identityComponentι B.Z ≫ B.i = identityComponentι A.Z ≫ A.i ≫ L.levi ≫ L.incl →
    let K := neutralPoints B.i
    let H := ((neutralPoints A.i).map L.chart.i.toMonoidHom).subgroupOf K
    let N := L.chart.U.subgroupOf K
    let P := (rationalPoints.map L.incl).range.subgroupOf K
    IsClosed (N : Set K) ∧ IsClosed (P : Set K) ∧ CompactSpace (LeftQuotient P) ∧
    (∀ (h : H) (n : N), h.val⁻¹ * n.val * h.val ∈ N) ∧
    (∃ e : H × N ≃ₜ P, ∀ q, (e q).val = q.1.val * q.2.val) ∧
    ∀ (dk : Measure K) [dk.IsHaarMeasure] (m : OrbitMeasure dk H)
      (dn : Measure N) [dn.IsHaarMeasure],
    ∃ b : C_c(K, ℝ), (∀ k, 0 ≤ b k) ∧
      let δ := dk.withDensity (fun k => ENNReal.ofReal (b k))
      IsFiniteMeasure δ ∧ (∀ᵐ k ∂δ, k ∈ tsupport b) ∧
      (dn.prod δ).map (fun z : N × K => leftQuotientMap H (z.1.val * z.2)) = m.ν

end Langlands.TraceFormula.Local
