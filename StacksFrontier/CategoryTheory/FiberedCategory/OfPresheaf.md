# Of Presheaf

Module `StacksFrontier.CategoryTheory.FiberedCategory.OfPresheaf`.

That `(f, 𝟙 (f^* x))` is a strongly cartesian lift of `f` — the source's claim that a morphism
`h` with `f ∘ h = g` determines one and only one lift `(h, ν)` of a given `(g, ψ)` — is Mathlib's
`Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift`, recorded with
`add_to_stacks` below.

## Selected declarations

- `CategoryTheory.PresheafOfCategories.objEquiv` (definition)
- `CategoryTheory.PresheafOfCategories.isFibered` (theorem)
- `CategoryTheory.PresheafOfCategories.comp_fiber` (theorem)
- `CategoryTheory.PresheafOfCategories.homEquiv` (definition)
- `CategoryTheory.PresheafOfCategories.pullback_comp_obj` (theorem)
- `CategoryTheory.presheafOfCategories` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedCategory/OfPresheaf.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 75 · add_to_stacks 02XV "the category `𝒮_F`" CategoryTheory.Pseudofunctor.CoGrothendieck
- Line 76 · add_to_sga "4 XVII 2.2.12" CategoryTheory.Pseudofunctor.CoGrothendieck
- Line 77 · add_to_stacks 02XV "the projection `p_F`" CategoryTheory.Pseudofunctor.CoGrothendieck.forget
- Line 78 · add_to_sga "4 I 8.3.2" "more general" CategoryTheory.Pseudofunctor.CoGrothendieck.forget
- Line 79 · add_to_stacks 02XV "`p_F` is a fibred category"   CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget
- Line 81 · add_to_sga "4 VI 6.1.3" "Fiberedness clause"   CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget
- Line 83 · add_to_sga "4 VI 7.1.4" "partial" CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget
- Line 84 · add_to_sga "4 XVII 2.2.12" "partial" CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget
- Line 85 · add_to_stacks 02XV "the strongly cartesian lift of `f`"   CategoryTheory.Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
- Line 146 · sga "4 VI 6.1.3" "strict functor case" — `instance isFibered : (presheafOfCategories F).p.IsFibered :=`
