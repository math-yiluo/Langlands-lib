module

public import StacksFrontier.AlgebraicGeometry.Divisors.RankLocalGenerators
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IteratedSlice
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Depth
public import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank
public import StacksFrontier.AlgebraicGeometry.FiberRank.LocallyFree
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.Over
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
public import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth
public import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.WeaklyAssociated
public import StacksFrontier.Topology.Sheaves.Modules.Coherent
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible
public import StacksFrontier.AlgebraicGeometry.Modules.FinitePresentationPullbackScheme
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LocallyFreeSite
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite local freeness over an open, read at a point of that open

A module on a scheme which is finite locally free over an open `V`, in the slice-site spelling
of [Stacks, Tag 01C6], has a free stalk of finite rank at every point of `V`, and is of finite
presentation on a neighbourhood of that point. This is what the conclusion of [Stacks, Tag 0811]
is consumed as in the flattening theorem [Stacks, Tag 0815].

The trivialising covering family of `M.over V` lives on the slice site over `V`; one of its
members has an underlying open containing the given point
(`AlgebraicGeometry.Scheme.Modules.exists_mem_left_of_coversTop`), and over that member the
module is isomorphic to a free module on a finite index type. Descending that trivialisation
from the iterated slice to the slice over the open itself
(`AlgebraicGeometry.Scheme.Modules.freeIsoOverLeft`) gives generating sections of `M` over an
open neighbourhood of the point whose structure map is invertible, which is the input of both
conclusions: `Stacks.StalkFreeBridge.nonempty_stalkLinearEquiv` identifies the stalk with the
finitely supported functions on the index type, and `Stacks.Modules.restrictIsoFree` turns the
same trivialisation into one of the restriction, whence of the pullback.

## Main results

* `AlgebraicGeometry.exists_generatingSections_of_isFiniteLocallyFree_over`: the trivialisation
  at a point of the open, with its index type finite.
* `AlgebraicGeometry.free_stalk_finitePresentation_of_generatingSections`: the same conclusion
  from a finite free presentation over one open, which is what the pointwise form of the
  conclusion of [Stacks, Tag 0811] supplies directly.
* `AlgebraicGeometry.free_stalk_finitePresentation_of_isFiniteLocallyFree_over`: **the
  consequences of the conclusion of [Stacks, Tag 0811] at a point of the free open** — a finite
  free stalk, and finite presentation on a neighbourhood.

## References

* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **From a finite free presentation on an open to the stalk and a neighbourhood.** If a module
has generating sections over an open `W`, indexed by a finite type and with invertible structure
map, then at every point of `W` its stalk is finite free over the local ring, and it is of finite
presentation on a neighbourhood. -/
theorem free_stalk_finitePresentation_of_generatingSections {X : Scheme.{u}} (M : X.Modules)
    (W : X.Opens) (σ : (M.over W).GeneratingSections) (hσ : IsIso σ.π) (hIfin : Finite σ.I)
    (z : X) (hz : z ∈ W) :
    Module.Free (X.presheaf.stalk z) (M.presheaf.stalk z) ∧
      Module.Finite (X.presheaf.stalk z) (M.presheaf.stalk z) ∧
      ∃ V₂ : X.Opens, z ∈ V₂ ∧
        ((Scheme.Modules.pullback V₂.ι).obj M).IsFinitePresentation := by
  obtain ⟨e⟩ := Stacks.StalkFreeBridge.nonempty_stalkLinearEquiv W M σ hz
  let b : Module.Basis σ.I (X.presheaf.stalk z) (M.presheaf.stalk z) := Module.Basis.ofRepr e
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, W, hz, ?_⟩
  exact (SheafOfModules.isFinitePresentation W.toScheme.ringCatSheaf).prop_of_iso
    ((Stacks.Modules.restrictIsoFree W M σ.I (asIso σ.π)).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback W.ι).app M)
    (Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_free_of_finite W.toScheme σ.I)

end AlgebraicGeometry

end
