import Langlands.TraceFormula.GeometricKernel.Basic
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.ArthurTruncation

/-! # Measurable descent of the modified geometric diagonal -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme ArthurTruncation

/-- The signed sum, for locally finite rational coset cutoffs, yields a
measurable function on the canonical quotient. Every choice of representatives
gives the same sum for each parabolic. -/
def DiagonalDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    let A := AdelicGroupPoints F G
    let Γ := AdelicGroupPoints.rationalSubgroup F G
    let Z := RestrictionSplitCentre.canonicalSubgroup F G
    let H := RestrictionSplitCentre.canonicalRationalSubgroup F G
    ∀ {I : Type} [Fintype I] (P : I → Subgroup A) (dim : I → ℕ)
      (cut : I → A → ℂ) (K : I → A → A → ℂ),
    (∀ i, P i ≤ Γ) →
    (∀ i, IsLocallyBoundedInvariant (P i) (cut i)) →
    (∀ i, Continuous (Function.uncurry (K i))) →
    (∀ i, ∀ t ∈ P i, ∀ x, K i (t * x) (t * x) = K i x x) →
    (∀ i, ∀ z ∈ Z, ∀ x, cut i (z * x) = cut i x ∧ K i (z * x) (z * x) = K i x x) →
    (∀ i, ∀ C : Set A, IsCompact C →
      {c : LeftCosetSpace ((P i).subgroupOf Γ) |
        ∃ x ∈ C, cut i ((c.out : Γ).val * x) ≠ 0}.Finite) →
    let k := modifiedDiagonal Γ P dim cut K
    let kQ := fun q : RestrictionSplitCentre.CanonicalQuotient F G => k (q.out : A)
    (∀ i, ∀ r : LeftCosetSpace ((P i).subgroupOf Γ) → Γ,
      (∀ c, LeftCosetSpace.mk ((P i).subgroupOf Γ) (r c) = c) →
      ∀ x : A, HasSum (fun c =>
        let y := (r c).val * x
        cut i y * K i y y) (parabolicDiagonal Γ (P i) (cut i) (K i) x)) ∧
    IsLocallyBoundedInvariant H k ∧ Measurable kQ ∧
    ∀ x : A, kQ (LeftCosetSpace.mk H x) = k x

end Langlands.TraceFormula.GeometricKernel
