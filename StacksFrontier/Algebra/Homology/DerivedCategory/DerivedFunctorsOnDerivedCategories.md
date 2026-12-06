# Resolving bounded complexes by a class of objects

Module `StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorsOnDerivedCategories`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be abelian and P a property of objects (`ObjectProperty A`) that some zero object satisfies. Suppose every X ∈ A admits a monomorphism into an object satisfying P. For an integer a and a cochain complex K with Hⁿ(K) = 0 for n < a, `CochainComplex.exists_quasiIso_prop_isStrictlyGE` gives a quasi-isomorphism K → L, with every Lⁿ satisfying P and Lⁿ a zero object for n < a. The map is degreewise monic if K is already strictly bounded below at a, that is Kⁿ = 0 for n < a.

If instead every X admits an epimorphism from an object satisfying P, `CochainComplex.exists_quasiIso_prop` gives a quasi-isomorphism L → K with P(Lⁿ) for all n and L strictly bounded above at a, when Hⁿ(K) = 0 for n > a. For K strictly bounded above at a, it also gives such a map that is degreewise epic.

The strict cases reindex over the natural numbers and build one degree at a time. On the monic side one embeds a pushout formed with the current opcycles and the next term of K; on the epic side one covers the dual pullback formed with cycles. The resulting maps induce cohomology isomorphisms by the abelian refinement criteria. Good truncation reduces the cohomological bounds to strict ones. Off-bound terms are transported to a zero object satisfying P; invariance of P under isomorphism is not assumed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05T6](https://stacks.math.columbia.edu/tag/05T6) | `exists_quasiIso_prop_isStrictlyGE` |  |
| [05T7](https://stacks.math.columbia.edu/tag/05T7) | `exists_quasiIso_prop` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/DerivedFunctorsOnDerivedCategories.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
