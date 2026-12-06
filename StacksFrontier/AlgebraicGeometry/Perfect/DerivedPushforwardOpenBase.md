# Derived pushforward commutes with restriction to an open

Module `StacksFrontier.AlgebraicGeometry.Perfect.DerivedPushforwardOpenBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be a morphism of schemes, `g : T ⟶ S` an open immersion, and `hsq` a Cartesian square with `f' : X' ⟶ T` and `g' : X' ⟶ X`; then `g'` is an open immersion. `AlgebraicGeometry.schemeDerivedPushforwardRestrictOpenIso` gives, for every object `E` of `D(𝒪_X)`, an isomorphism `(Rf_* E)|_T ≅ Rf'_*(E|_{X'})`, where `Rf_*` is `schemeDerivedPushforward` and the restrictions are the functors on derived categories induced by the exact functors `Scheme.Modules.restrictFunctor g` and `Scheme.Modules.restrictFunctor g'`.

The proof instantiates the open base change isomorphism `Stacks.Cohomology.derivedPushforwardRestrictIso` at the square of ringed spaces. Pullback along an open immersion preserves finite limits, so its induced functor on derived categories is a right derived functor of itself; restriction is then identified with this pullback on both edges.

`AlgebraicGeometry.schemeDerivedPushforwardRestrictOpensIso` specializes to an open `U ⊆ S`, with `T = U`, `X' = f ⁻¹ᵁ U`, `f' = f ∣_ U` and the square `isPullback_morphismRestrict`. There is no boundedness or quasi-coherence hypothesis on `E`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08FE](https://stacks.math.columbia.edu/tag/08FE) | `schemeDerivedPushforwardRestrictOpenIso` | for schemes, at the derived direct image of Tag 079W, with restriction to an open subscheme on the restriction edges |
| [08FE](https://stacks.math.columbia.edu/tag/08FE) | `schemeDerivedPushforwardRestrictOpensIso` | for schemes, at the restriction of f to the preimage of an open of the base |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/DerivedPushforwardOpenBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
