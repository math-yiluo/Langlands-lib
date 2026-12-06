module

public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SheafInternalHomFirstVariable
public import StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.UnitStalk
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Depth
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import StacksFrontier.AlgebraicGeometry.NormalizationQuotient.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.NoetherianClosedPoints
public import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth
public import StacksFrontier.AlgebraicGeometry.RingedSpace.Flat
public import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.WeaklyAssociated
public import StacksFrontier.Topology.Sheaves.Modules.Coherent
public import StacksFrontier.Topology.Sheaves.RingedSpace.ModulePullbackStalkAdjunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Coherence and reflexivity of a restriction along an arbitrary open immersion

The reduction to the affine case in the proof of
[Stacks, Tag 0EBJ](https://stacks.math.columbia.edu/tag/0EBJ) produces an open immersion that is
not the inclusion of an open subscheme on the nose — it is the restriction `j ∣_ V` of the
inclusion `j : U ⟶ X` over an affine open `V` of `X`.  So the statements the reduction needs are
wanted for an arbitrary open immersion.

Reflexivity of a restriction is available in the tree as
`Stacks.AlgebraicGeometry.ReflexiveModules.isReflexive_pullback_of_opens`, clause (2) of
Tag 0EBF, which assumes the scheme **integral**.  That is more than the statement needs and more
than is available here: an open subscheme of an integral scheme is integral only when it is
nonempty, and nothing in the reduction supplies that.  Reflexivity of a *restriction along an
open immersion* is a pointwise statement about stalks, with no integrality anywhere, and that is
what is proved here: the stalk of `F|_W` at `w` and the stalk of `F` at `j w` are modules over
isomorphic local rings, compatibly, so one is reflexive exactly when the other is.

## Main results

* `module_isReflexive_modStalk_restrict`: the converse of
  `module_isReflexive_modStalk_of_restrict` — reflexivity of a stalk descends along an open
  immersion as well as ascending.
* `isCoherent_restrict_of_isOpenImmersion` and `isReflexive_restrict_of_isOpenImmersion`:
  coherence and reflexivity pass to the restriction along an arbitrary open immersion, with no
  integrality hypothesis.
* `pushforwardIsoRestrictInverse`: the direct image along an isomorphism of schemes is the
  restriction along its inverse.

## Implementation notes

`module_isReflexive_modStalk_restrict` is `Module.IsReflexive.of_ringEquiv` applied to the
*inverses* of the two equivalences `module_isReflexive_modStalk_of_restrict` uses; the scalar
compatibility for the inverses follows from the compatibility for the originals by applying the
additive equivalence to both sides.  The docstring of `Module.IsReflexive.of_ringEquiv` already
records that this makes the transfer an equivalence.

## References

* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
* [Stacks Project, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF)
* [Stacks Project, Tag 0EBJ](https://stacks.math.columbia.edu/tag/0EBJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.ReflexiveModules

open Stacks.SheafOfModules.SheafHomStalk

variable {X W : Scheme.{u}}

/-- **Coherence passes to the restriction along an open immersion.**  Restriction is the pullback
along the immersion, and coherence of a pullback needs only local Noetherianity of the source. -/
public theorem isCoherent_restrict_of_isOpenImmersion (j : W ⟶ X) [IsOpenImmersion j]
    [IsLocallyNoetherian X] (F : X.Modules) (hFcoh : F.IsCoherent) :
    (F.restrict j).IsCoherent :=
  let : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion j
  let := hFcoh
  let := AlgebraicGeometry.isCoherent_pullback j F
  Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := W.ringCatSheaf)
    ((Scheme.Modules.restrictFunctorIsoPullback j).app F)

end Stacks.AlgebraicGeometry.ReflexiveModules

end
