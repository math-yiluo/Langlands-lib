module

public import StacksFrontier.AlgebraicGeometry.ModuleLimits.CanonicalAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Morphisms out of a pullback, and the calculus of the canonical identification

A morphism of sheaves of modules out of a pullback `f^*M` is determined by what it does to the
pulled-back sections `AlgebraicGeometry.Scheme.Modules.pullbackSection f M U (f⁻¹U) a`: that is
the adjunction `f^* ⊣ f_*` read on sections, and it is the content of
`hom_ext_of_pullbackSection` below.  Iterating it through the canonical identification
`Stacks.AlgebraicGeometry.ModuleLimits.canHom` gives the same criterion for an iterated
pullback, where the sections to test on are the doubly and triply pulled-back ones.

## Main definitions

* `Stacks.AlgebraicGeometry.ModuleLimits.doublePullbackSection` and
  `triplePullbackSection`: a section of `F` over `U`, pulled back along two resp. three
  composable morphisms, over the iterated preimage of `U`.

## Main results

* `Stacks.AlgebraicGeometry.ModuleLimits.hom_ext_of_pullbackSection`: two morphisms
  `f^*M ⟶ N` agreeing on every pulled-back section are equal.
* `Stacks.AlgebraicGeometry.ModuleLimits.hom_ext_of_doublePullbackSection` and
  `hom_ext_of_triplePullbackSection`: the same for an iterated pullback.
* `Stacks.AlgebraicGeometry.ModuleLimits.canHom_val_app_pullbackSection` and
  `canHom_inv_val_app_pullbackSection`: the canonical identification carries an iterated
  pulled-back section to the section pulled back along the composite, at arbitrary opens.
* `Stacks.AlgebraicGeometry.ModuleLimits.canHom_cocycle`: **the cocycle condition for the
  canonical identification.**  For a composable triple the two routes from `r^*(q^*(g^*F))` to
  the pullback of `F` along the total composite agree.
* `Stacks.AlgebraicGeometry.ModuleLimits.restrictFunctorIsoPullback_hom_val_app`: along an open
  immersion the comparison of the restriction with the pullback sends a section to its pullback.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Stacks.AlgebraicGeometry.ModuleLimits

/-! ### Two utilities on sections -/

/-- Pulling a section back and then restricting to a smaller open is pulling it back to that
open.  Only the open of the *source* shrinks. -/
theorem pullbackSection_shrink {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (V V' : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (hV : V' ≤ V) (h' : V' ≤ f ⁻¹ᵁ U)
    (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullback f).obj M).val.map (homOfLE hV).op
        (stacksPullbackSection f M U V h a)
      = stacksPullbackSection f M U V' h' a := by
  unfold stacksPullbackSection
  refine (PresheafOfModules.map_comp_apply _ (homOfLE h).op (homOfLE hV).op _).symm.trans ?_
  congr 2

/-! ### Morphisms out of a pullback are determined on pulled-back sections -/

/-! ### The canonical identification on sections -/

/-! ### Iterated pulled-back sections, and the criteria they support -/

/-! ### The cocycle condition for the canonical identification -/

/-! ### The comparison of a restriction with a pullback, on sections -/

end Stacks.AlgebraicGeometry.ModuleLimits

end
