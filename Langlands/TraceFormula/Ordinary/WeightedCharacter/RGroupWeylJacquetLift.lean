import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility
import Langlands.Representation.Jacquet.Normalized
import Mathlib.RepresentationTheory.Irreducible

/-! # Lifting prescribed values of Jacquet evaluations -/

noncomputable section

open Langlands.Jacquet
open scoped NNReal

universe u v w r

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- Individual and simultaneous lifting on compact fixed vectors for
irreducible quotients of a normalized Jacquet module. The obstruction
for a pair is an identification of the two quotient maps. -/
def WeylJacquetLiftStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N M Nbar : Subgroup G), IsClosed (M : Set G) →
    ∀ (hMN : M ≤ Subgroup.normalizer N) (δ : M →* ℝ≥0ˣ), IsOpen (δ.ker : Set M) →
    ∀ (K : OpenSubgroup G), IsCompact (K : Set G) →
    ∀ (z : G), IsIwahoriContraction K N M Nbar z →
    ∀ (E : Type v) [AddCommGroup E] [Module ℂ E] (π : Representation ℂ G E), IsSmooth π →
    FiniteDimensional ℂ (fixedVectors π K.toSubgroup) →
    let σ := normalizedActionOfModulus π N M hMN δ
    let L := K.toSubgroup.comap M.subtype
    let q := fun x : fixedVectors π K.toSubgroup => Jacquet.mk π N (x : E)
    ∀ (Y : Type w) [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ M Y)
      (f : σ.IntertwiningMap τ), τ.IsIrreducible → f ≠ 0 →
    (∀ x, f (q x) ∈ fixedVectors τ L) ∧
    (∀ y ∈ fixedVectors τ L, ∃ x, f (q x) = y) ∧
    ∀ (Z : Type r) [AddCommGroup Z] [Module ℂ Z] (υ : Representation ℂ M Z)
      (g : σ.IntertwiningMap υ), υ.IsIrreducible → g ≠ 0 →
    (¬ ∃ e : τ.Equiv υ, ∀ v, g v = e (f v)) →
    ∀ y ∈ fixedVectors τ L, ∀ a ∈ fixedVectors υ L, ∃ x, f (q x) = y ∧ g (q x) = a

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
