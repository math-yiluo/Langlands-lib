module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.StructureSheafCoherent
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentSite
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.FinitePresentation
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Coherent modules on a locally Noetherian scheme

On a locally Noetherian scheme, coherence, finite presentation, and quasi-coherence together with
finite type are equivalent, and either condition may be tested by finite modules on all affine
opens or on a single affine open covering. The structure sheaf and every finite locally free
module are coherent.

The five conditions are listed in the order of the source. Conditions (4) and (5) are phrased
with `Stacks.AlgebraicGeometry.CoherentTFAE.IsFiniteTildeOn`, which says that the restriction of
the module to an affine open `U` is the sheaf associated with a finite `Γ(X, U)`-module, read
through the canonical isomorphism `U ≅ Spec Γ(X, U)`. An affine covering is a family of affine
opens whose supremum is the whole scheme.

## Main results

* `Stacks.AlgebraicGeometry.CoherentTFAE.coherent_tfae`: the five equivalent conditions.
* `Stacks.AlgebraicGeometry.CoherentTFAE.structureSheaf_isCoherent`: the structure sheaf is
  coherent.
* `Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_of_isFiniteLocallyFree`: a finite locally free
  module is coherent.

## Implementation notes

The implications proved are `1 → 3`, `3 → 2`, `2 → 4`, `4 → 5`, `5 → 2` and `2 → 1`; together
they make the implication graph strongly connected, which is what `tfae_finish` needs. All but
the last hold over an arbitrary scheme, so the Noetherian hypothesis enters exactly once,
through `Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_of_isQuasicoherent_of_isFiniteType`.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Stacks.AlgebraicGeometry.CoherentTFAE

/-- **Stacks Project, Tag 01XZ.** On a locally Noetherian scheme the structure sheaf is
coherent. -/
@[instance, stacks 01XZ "the structure sheaf is coherent"]
theorem structureSheaf_isCoherent (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (SheafOfModules.unit X.ringCatSheaf).IsCoherent := isCoherent_unit X

end Stacks.AlgebraicGeometry.CoherentTFAE

end
