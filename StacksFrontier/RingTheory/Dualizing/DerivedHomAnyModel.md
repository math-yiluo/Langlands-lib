# Derived coextension in arbitrary derived-category models

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomAnyModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring homomorphism `f : A →+* B`, derived coextension `RHom_A(B, −) : D(A) ⥤ D(B)` is right adjoint to the exact derived restriction of scalars, for arbitrary chosen models of the two derived categories (`HasDerivedCategory` instances that need not be the standard ones).

- `Dualizing.AnyModel.coextendScalars_hasPointwiseRightDerivedFunctor`: coextension of scalars has a pointwise total right derived functor into any chosen `D(B)`, by the K-injective resolution criterion (every complex of `A`-modules has a quasi-isomorphism into a K-injective complex).
- `Dualizing.AnyModel.derivedHom`: that total right derived functor.
- `Dualizing.AnyModel.restrictScalarsDerived_adj_derivedHom` (Stacks Tag 0A70): there is an adjunction `(restrictScalars f).mapDerivedCategory ⊣ derivedHom f`. It is obtained from the adjunction on homotopy categories by deriving both sides: on the right, values are computed at K-injective resolutions; on the left, restriction of scalars already inverts quasi-isomorphisms.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A70](https://stacks.math.columbia.edu/tag/0A70) | `restrictScalarsDerived_adj_derivedHom` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomAnyModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.AnyModel.derivedHom_eq_standard`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
