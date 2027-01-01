import Langlands.TraceFormula.Local.ArthurPositionStatement
import Langlands.TraceFormula.Local.ArthurDisplacedWeight

/-! # Rational dependence of the radical conjugator on the central parameter -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus eval)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

set_option maxHeartbeats 1200000 in
/-- On a polynomial family of unipotent elements of the neutral Levi
centralizer, the displacement is inverted by polynomials in the orbit and
radical coordinates, the inverse root characters and the reciprocals of
one minus those characters. -/
def ArthurConjugatorStatement : Prop :=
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
    let N := U.map K.subtype
    let j := identityComponentι J.levi.Z ≫ J.levi.i
    let I := ((restrictedRoots a R).erase 0).image X.χ
    let c := fun t : Torus F T => fun β : I => (eval β.val t : F)⁻¹
    letI : MeasurableSpace F := borel F
    ∃ (d : ℕ) (D : (Fin d → F) ≃ₜ U),
      (∀ dx : Measure (Fin d → F), dx.IsAddHaarMeasure → (dx.map D).IsHaarMeasure) ∧
      (∀ x, D (-x) = (D x)⁻¹) ∧
      (∀ (m : ℕ) (ρ : MatrixRepresentation G (Fin m)),
        ∃ P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d) F), ∀ x i k,
          ρ.rationalMatrix (D x).val.val i k = MvPolynomial.eval x (P i k)) ∧
      ∀ (α : Type) [Fintype α] (O : Set (α → F))
        (r : (α → F) → rationalPoints (identityComponent J.levi.Z)),
      (∀ z ∈ O, IsUnipotentRational (rationalPoints.map j (r z))) →
      (∀ (m : ℕ) (ρ : MatrixRepresentation (identityComponent J.levi.Z) (Fin m)),
        ∃ P : Matrix (Fin m) (Fin m) (MvPolynomial α F), ∀ z ∈ O, ∀ i k,
          ρ.rationalMatrix (r z) i k = MvPolynomial.eval z (P i k)) →
      ∃ q : Fin d → MvPolynomial ((↥I ⊕ ↥I) ⊕ (α ⊕ Fin d)) F,
        ∀ t ∈ offRootWalls R a F X.χ, ∀ z ∈ O, ∀ x : Fin d → F,
        let A := L.chart.i (X.cen t)
        let B := L.chart.i (rationalPoints.map j (r z))
        let v : N := ⟨(D x).val.val, (D x).val, (D x).property, rfl⟩
        let y := fun i => MvPolynomial.eval
          (Sum.elim (Sum.elim (c t) (fun β => (1 - c t β)⁻¹)) (Sum.elim z x)) (q i)
        (∃! n : N, A * (B * v.val) = n.val⁻¹ * (A * B) * n.val) ∧
        ArthurRho.conjugator N A B v = (D y).val.val

end Langlands.TraceFormula.Local
