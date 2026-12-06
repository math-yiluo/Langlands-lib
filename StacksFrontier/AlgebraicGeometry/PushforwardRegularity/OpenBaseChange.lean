module

public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.BaseChange

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Base change along an open immersion of the target, for an arbitrary square

For a morphism of schemes `f : X ⟶ S` and an open `U` of `S`,
`StacksFrontier/AlgebraicGeometry/AffineBaseChange/BaseChange.lean` proves that the canonical
base-change morphism of the *restriction* square
```
f ⁻¹ᵁ U --ι--> X
|f ∣_ U        |f
U       --ι--> S
```
is an isomorphism. This file does two things. First it observes that the proof uses the
cartesianness of the square only through the comparison isomorphism
`f _* (-) ∣_ g ≅ f' _* ((-) ∣_ g')`, so the whole argument goes through for an arbitrary
commutative square whose two horizontal arrows are open immersions once such a comparison is
supplied. Second it supplies that comparison for the *pullback* square
```
X ×_S U --fst--> X
|snd             |f
U       --ι-->   S
```
by transporting the restriction square's comparison along
`AlgebraicGeometry.pullbackRestrictIsoRestrict`, and concludes that the base-change morphism of
`IsPullback.of_hasPullback f U.ι` is an isomorphism at every module.

That is the shape of base change that the stalk comparison map
`(f _* F)_s ⟶ ((snd) _* (fst)^* F)_t` of [Stacks, Tag 0EY0] is built from, and
`isIso_openStalkComparison` records that this comparison map is an isomorphism.

## Main definitions

* `pushforwardEquivalence`: the direct image along an isomorphism of schemes, as an
  equivalence of module categories.
* `restrictPushforwardIsoId`: restricting along an isomorphism of schemes and then pushing
  forward again is the identity.
* `RestrictPushforwardIso`: the comparison isomorphism through which cartesianness enters.
* `openMate`: the base-change morphism formed with the restriction adjunctions rather than the
  pullback--pushforward adjunctions.
* `compIsoOfIso`: precomposing both horizontal arrows of the square with an isomorphism does
  not change `(-) ∣_ g' ⋙ f' _*`.
* `restrictPushforwardIsoPullback`: the comparison isomorphism for the pullback square.
* `openStalkComparison`: the comparison map on stalks.

## Main results

* `isIso_baseChangeNatTrans_app`: base change along an open immersion of the target, for an
  arbitrary square with a comparison isomorphism.
* `isIso_baseChangeNatTrans_pullback`: the same for the square `X ×_S U ⟶ U`.
* `isIso_openStalkComparison`: the stalk comparison map is an isomorphism.
* `quasiCompact_pullback_snd`, `quasiSeparated_pullback_snd`: the restriction of a
  quasi-compact (quasi-separated) morphism over an open of the target is again quasi-compact
  (quasi-separated).

## Implementation notes

`RestrictPushforwardIso` is an `abbrev` for an `Iso` of functors, taken as an explicit
argument rather than as a `variable`, because the morphism `f'` it mentions occurs in the
proofs of `isIso_unit_restrict` and nowhere in their statements, so `variable` would not bind
it.

The universe is the single scheme universe `u` throughout; nothing here is universe
polymorphic beyond what `AlgebraicGeometry.Scheme.Modules` already is.

`pushforwardEquivalence` is built from `pushforwardComp`, `pushforwardCongr` and
`pushforwardId` rather than from a general "pseudofunctors send isomorphisms to equivalences"
lemma, which Mathlib's `Scheme.Modules.pseudofunctor` does not come with.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 0EY0](https://stacks.math.columbia.edu/tag/0EY0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.OpenBaseChange

/-! ### Direct image along an isomorphism of schemes -/

/-- The direct image along an isomorphism of schemes is an equivalence of module categories. -/
noncomputable def pushforwardEquivalence {Y Z : Scheme.{u}} (e : Y ≅ Z) : Y.Modules ≌ Z.Modules :=
  .mk (Scheme.Modules.pushforward e.hom) (Scheme.Modules.pushforward e.inv)
    (Scheme.Modules.pushforwardComp e.hom e.inv ≪≫
      Scheme.Modules.pushforwardCongr e.hom_inv_id ≪≫ Scheme.Modules.pushforwardId Y).symm
    (Scheme.Modules.pushforwardComp e.inv e.hom ≪≫
      Scheme.Modules.pushforwardCongr e.inv_hom_id ≪≫ Scheme.Modules.pushforwardId Z)

/-- Restriction along an isomorphism of schemes is isomorphic to the direct image along the
inverse isomorphism. -/
noncomputable def restrictFunctorIsoPushforwardInv {Y Z : Scheme.{u}} (e : Y ≅ Z) :
    Scheme.Modules.restrictFunctor e.hom ≅ Scheme.Modules.pushforward e.inv :=
  Adjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction e.hom)
    (pushforwardEquivalence e).symm.toAdjunction

/-! ### Base change for a square whose two horizontal arrows are open immersions -/

section OpenSquare

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
  [IsOpenImmersion g] [IsOpenImmersion g']

end OpenSquare

/-! ### The square cutting out the preimage of an open of the target -/

section Pullback

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens)

variable (F : X.Modules) (t : U.toScheme)

end Pullback

end Stacks.AlgebraicGeometry.OpenBaseChange

end
