import Langlands.TraceFormula.Local.RaoLogarithmStatement
import Langlands.TraceFormula.Local.TwistedOrbitAveragingStatement
import Langlands.Endoscopy.Weighted.RaoExponential
import Langlands.Endoscopy.Weighted.RaoDensity

/-! # Polynomial coordinates for the unipotent orbit with a finite stabilizer fiber -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped ENNReal CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted.Unramified
open QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- Rao coordinates with a compact averaging measure and the finite sum over
components left visible on the quotient. -/
def ArthurRaoStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom J.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive J → ∀ (j : J ⟶ G), IsClosedSubgroup j → ∀ u : rationalPoints J,
    IsUnipotentRational (rationalPoints.map j u) →
    ∀ {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (e : rationalPoints J ≃ₜ* H),
    let C := (TwistedSpace.ofAut (MulEquiv.refl H)).centralizer (e u)
    ∀ {Z : Subgroup H}, Z ≤ C → ∀ [Finite (LeftQuotient (Z.subgroupOf C))]
      {dh : Measure H} [dh.IsHaarMeasure] [dh.IsMulRightInvariant] (m : OrbitMeasure dh Z),
    letI : MeasurableSpace F := borel F
    ∃ (α : Type) (_ : Fintype α) (O : Set (α → F)) (D : MvPolynomial α F)
      (E : (α → F) → rationalPoints J) (B : (α → F) → H),
      IsOpen O ∧ (∃ x ∈ O, MvPolynomial.eval x D ≠ 0) ∧ IsClosedEmbedding E ∧
      (∀ (n : ℕ) (ρ : MatrixRepresentation J (Fin n)),
        ∃ p : Matrix (Fin n) (Fin n) (MvPolynomial α F), ∀ x a b,
          ρ.rationalMatrix (E x) a b = MvPolynomial.eval x (p a b)) ∧
      Measurable B ∧ (∀ x ∈ O, (B x)⁻¹ * e u * B x = e (E x)) ∧
      ∃ (dx : Measure (α → F)) (δ : Measure H) (K : Set H) (c : ℝ),
        dx.IsAddHaarMeasure ∧ IsFiniteMeasure δ ∧ IsCompact K ∧ δ Kᶜ = 0 ∧ 0 < c ∧
        letI := Fintype.ofFinite (LeftQuotient (Z.subgroupOf C))
        let ν := dx.withDensity (raoDensity O D)
        m.ν = ENNReal.ofReal c • ∑ q : LeftQuotient (Z.subgroupOf C),
          (δ.prod ν).map (fun z => leftQuotientMap Z (q.out.val * (B z.2 * z.1)))

end Langlands.TraceFormula.Local
