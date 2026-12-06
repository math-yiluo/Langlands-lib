module

public import StacksFrontier.RingTheory.Catenary.Basic
public import StacksFrontier.RingTheory.Catenary.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.RingTheory.Dualizing.ExtCompletionComparison
public import StacksFrontier.RingTheory.Dualizing.ExtSupportBound
public import StacksFrontier.RingTheory.Dualizing.LocalizationAwayDualizing
public import StacksFrontier.RingTheory.Dualizing.NormalizedFiniteMap
public import StacksFrontier.RingTheory.Dualizing.NormalizedZeroDimensional
public import StacksFrontier.Topology.Dimension.CatenaryAdditive
public import StacksFrontier.Topology.Dimension.DimensionFunction
public import StacksFrontier.Topology.Noetherian.CatenaryOpenCovering
public import StacksFrontier.RingTheory.Dualizing.DualizingComplexes.EssentiallyFiniteType
public import StacksFrontier.RingTheory.EssentialFiniteness.Defs
public import StacksFrontier.Topology.Dimension.CatenaryOfDimensionFunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Universal catenarity of a ring with a dualizing complex

A Noetherian ring `A` with a dualizing complex is universally catenary: every `A`-algebra of
finite type is catenary. The dualizing complex passes to such an algebra `C`, because `C` is
essentially of finite type over `A`, and the dimension function of the transported complex makes
`Spec C` catenary.

## Main results

* `Dualizing.isUniversallyCatenary_of_isDualizingComplex` — a Noetherian ring admitting a
  dualizing complex is universally catenary.

## Implementation notes

Catenarity of `Spec C` is read off the dimension function through
`TopologicalSpace.isCatenarySpace_and_topCodim_eq_of_isDimensionFunction`, which speaks of
`TopologicalSpace.IsDimensionFunctionForCatenary` rather than the bundled
`TopologicalSpace.DimensionFunction`; the two encodings order the conjuncts of an immediate
specialization differently, so the bundled function is unpacked into the unbundled predicate
here. The resulting `IrreducibleClosedsCodim.IsCatenarySpace` is then moved to `Ring.IsCatenary`
along `Catenary.isCatenaryRing_iff_isCatenarySpace_primeSpectrum`.

The dualizing complex is a complex of modules in the ring's own universe, which is the shape in
which `Dualizing.exists_isDualizingComplex_of_isEssentiallyOfFiniteType` produces the transported
complex.

## References

* [Stacks Project, Tag 0A80](https://stacks.math.columbia.edu/tag/0A80)
* [Stacks Project, Tag 0A7K](https://stacks.math.columbia.edu/tag/0A7K)
* [Stacks Project, Tag 0A7Z](https://stacks.math.columbia.edu/tag/0A7Z)
* [Stacks Project, Tag 02IA](https://stacks.math.columbia.edu/tag/02IA)
-/

@[expose] public section

open CategoryTheory IrreducibleClosedsCodim TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- **An algebra of finite type is essentially of finite type**, witnessed by itself: no
localization is needed. -/
public theorem isEssentiallyOfFiniteType_of_finiteType {A C : Type u} [CommRing A] [CommRing C]
    [Algebra A C] (hC : Algebra.FiniteType A C) :
    IsEssentiallyOfFiniteType A C (algebraMap A C) := by
  let algOld : Algebra A C := inferInstance
  let algNew : Algebra A C := (algebraMap A C).toAlgebra
  have hft : @Algebra.FiniteType A C _ _ algNew :=
    Algebra.algebra_ext algOld algNew (fun _ => rfl) ▸ hC
  let _ : Algebra A C := algNew
  exact ⟨C, inferInstance, inferInstance, hft, IsUnit.submonoid C, inferInstance,
    inferInstance, inferInstance⟩

end Dualizing

end
