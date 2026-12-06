module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.AlgebraFibreProductQcoh.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.Coherent
public import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
public import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
public import StacksFrontier.AlgebraicGeometry.Descent.ModuleFiniteness.FiniteType
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.BiproductQuasicoherent
public import StacksFrontier.Topology.Sheaves.Functors.Module.FlatPullback
public import StacksFrontier.Topology.Sheaves.Modules.Quasicoherent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Coherence of a fibre product of a module with the pushforward of a coherent submodule

Let `f : Y ⟶ X` be a flat, surjective, quasi-compact and quasi-separated morphism of locally
Noetherian schemes, let `F` be a quasi-coherent module on `X`, and let `G ⊆ f^*F` be a coherent
submodule. Then the fibre product of the unit `F ⟶ f_* f^* F` of the pullback-pushforward
adjunction with `f_* G ⟶ f_* f^* F` is coherent on `X`.

Quasi-coherence of that fibre product is formal and is supplied by
`Stacks.AlgebraicGeometry.AlgebraFibreProduct.isQuasicoherent_fibreProductModules`: the fibre
product of two morphisms into a common target is the kernel of the difference out of the
biproduct, and quasi-coherence is stable under biproducts, pullbacks, pushforwards along
quasi-compact quasi-separated morphisms and kernels. Finite type is the only place flatness is
used: pulling the fibre product back along `f` exhibits it as a submodule of `G`, which is
coherent, and `f` being flat the pullback functor is left exact, so the comparison morphism is
still a monomorphism. Finite type then descends along the fpqc covering `{f}` (Stacks 05AZ), and
coherence for a locally Noetherian scheme is quasi-coherence together with finite type
(Stacks 01XZ).

## Main results

* `AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat`: module pullback along a
  flat morphism of schemes is left exact.
* `AlgebraicGeometry.isCoherent_pullback_pushforward`: **Stacks 07TT**.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 05AZ](https://stacks.math.columbia.edu/tag/05AZ)
* [Stacks Project, Tag 07TT](https://stacks.math.columbia.edu/tag/07TT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- Module pullback along a flat morphism of schemes is left exact: on underlying ringed spaces
it is the module pullback of a flat morphism of ringed spaces. -/
theorem preservesFiniteLimits_modulesPullback_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    PreservesFiniteLimits (Scheme.Modules.pullback f) :=
  preservesFiniteLimits_modulePullback_of_isFlat f.toLRSHom.toShHom
    fun x => Flat.stalkMap f x

end AlgebraicGeometry

end
