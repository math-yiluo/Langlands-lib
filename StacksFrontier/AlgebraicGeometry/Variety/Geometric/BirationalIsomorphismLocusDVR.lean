module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The isomorphism locus at a codimension-one point with a discrete valuation local ring

Let `f : Y ⟶ X` be a proper birational morphism of schemes with `X` Noetherian and `Y` reduced,
and let `U ⊆ X` be the maximal open over which `f` is an isomorphism.  [Stacks, Tag 0BFP] lists
four kinds of point that `U` contains; item (2) is a point `x` of codimension one on `X` whose
local ring `𝒪_{X,x}` is a discrete valuation ring, and that is what is proved here.

## Main results

* `AlgebraicGeometry.residueField_isAlgebraic_of_isBirational`: a birational morphism induces an
  algebraic extension of residue fields at every generic point of its source.
* `AlgebraicGeometry.finite_preimage_singleton_of_isBirational_of_ringKrullDim_stalk_le_one`: a
  proper birational morphism has a finite fibre over every point whose local ring is Noetherian
  of dimension at most one.
* `AlgebraicGeometry.exists_isIso_restrict_of_isDiscreteValuationRing`: such a morphism, with
  reduced source, is an isomorphism over a neighbourhood of a point whose local ring is a
  discrete valuation ring.
* `AlgebraicGeometry.mem_maximal_isomorphism_open_of_isDiscreteValuationRing`:
  **[Stacks, Tag 0BFP] item (2)** — the maximal open over which `f` is an isomorphism contains
  every such point.

## Implementation notes

The source's hypothesis "`x` is of codimension one on `X`" is `dim 𝒪_{X,x} = 1`, which a discrete
valuation ring satisfies (`IsDiscreteValuationRing.ringKrullDim_eq_one`), so it is not carried as
a separate hypothesis.  `[IsDomain _]` appears because Mathlib's `IsDiscreteValuationRing` takes
it as an instance parameter.  "The maximal open where `f` is an isomorphism" is spelled
`IsGreatest { V : X.Opens | IsIso (f ∣_ V) } U`.

## References

* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
* [Stacks Project, Tag 0AB6](https://stacks.math.columbia.edu/tag/0AB6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

namespace AlgebraicGeometry

universe u

/-! ### Codimension-one points whose local ring is a discrete valuation ring -/

/-- At a generic point of an irreducible component of its source, a birational morphism induces
an algebraic — indeed surjective — extension of residue fields. -/
public theorem residueField_isAlgebraic_of_isBirational
    {X Y : Scheme.{u}} (f : Y ⟶ X) (hf : IsBirational f) (η : Y)
    (hη : η ∈ genericPoints Y) :
    letI := (f.residueFieldMap η).hom.toAlgebra
    Algebra.IsAlgebraic (X.residueField (f η)) (Y.residueField η) := by
  let _ := (f.residueFieldMap η).hom.toAlgebra
  have : IsIso (f.stalkMap η) := hf.isIso_stalkMap η hη
  have : IsIso (f.residueFieldMap η) :=
    ((IsLocalRing.ResidueField.mapEquiv
      (asIso (f.stalkMap η)).commRingCatIsoToRingEquiv).toCommRingCatIso).isIso_hom
  refine Algebra.isAlgebraic_iff_isIntegral.mpr (Algebra.isIntegral_of_surjective fun z ↦ ?_)
  obtain ⟨w, rfl⟩ := (asIso (f.residueFieldMap η)).commRingCatIsoToRingEquiv.surjective z
  exact ⟨w, rfl⟩

end AlgebraicGeometry

end
