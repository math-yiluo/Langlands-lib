import Langlands.GroupScheme.Rational.NormKernelContractingPoint

/-! # Separation of Weyl translates modulo compact subgroups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- The ratio of two inverse conjugates of a contracting cocharacter point
escapes every compact set under powering if the normalizer elements have
different left cosets modulo the cocharacter centralizer. -/
def WeylCocharacterSeparationStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G), IsSplitSubtorus i →
    ∀ (c : cocharacterLattice S) (t : Fˣ), Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0) →
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let χ := CommGroupScheme.groupHom c ≫ i
    let z := cocharPoint χ t
    let y := fun n : normalizerPoints i => (n : rationalPoints G)⁻¹ * z * (n : rationalPoints G)
    ∀ n m : normalizerPoints i, ((m * n⁻¹ : normalizerPoints i) : rationalPoints G) ∉
      (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) →
    ∀ C : Set (rationalPoints G), IsCompact C → ∀ᶠ k : ℕ in atTop, (y n * (y m)⁻¹) ^ k ∉ C

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
