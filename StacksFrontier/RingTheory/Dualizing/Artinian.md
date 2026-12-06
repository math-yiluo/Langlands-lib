# Matlis biduality over an Artinian local ring

Module `StacksFrontier.RingTheory.Dualizing.Artinian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative Artinian local ring and `E` an injective hull of its residue field `κ`, given by an essential monomorphism `i : κ ⟶ E` with `E` in the universe of `R`. For a finite `R`-module `M`, `length_linearMap_eq` gives `length_R(Hom_R(M, E)) = length_R(M)`. The image of `κ` is the socle of `E` by essentiality, so the dual of a simple module has length one; injectivity of `E` makes dualization exact, and induction on a composition series proves the equality. Applied to `M = R` it gives `finite_of_isInjectiveHull_residueField`: `E` is a finite `R`-module.

`evaluation_bijective_of_isInjectiveHull` proves that the evaluation map `M → Hom_R(Hom_R(M, E), E)` is bijective: nonzero elements are detected by maps into `E` using the socle and injectivity, and the two modules have equal finite length. Taking `M = R` and `Hom_R(R, E) ≅ E` gives `algebraMap_end_bijective_of_isInjectiveHull`: the scalar-action map `R → End_R(E)` is bijective.

The module docstring also announces the dual functor on finitely generated modules, its anti-equivalence and exactness; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08YX](https://stacks.math.columbia.edu/tag/08YX) | `length_linearMap_eq` | length equality |
| [08YX](https://stacks.math.columbia.edu/tag/08YX) | `finite_of_isInjectiveHull_residueField` | finiteness of the injective hull |
| [08YY](https://stacks.math.columbia.edu/tag/08YY) | `evaluation_bijective_of_isInjectiveHull` | the evaluation map |
| [08YY](https://stacks.math.columbia.edu/tag/08YY) | `algebraMap_end_bijective_of_isInjectiveHull` | the endomorphism ring |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Artinian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 21 are kept. The 8 left out are not needed by the results for which the extract is made: `Dualizing.injectiveHullDual`, `Dualizing.injectiveHullDualEvaluation`, `Dualizing.injectiveHullDualEvaluation_isIso`, `Dualizing.injectiveHullDualEvaluation_isIso_private`, `Dualizing.injectiveHullDualObj`, `Dualizing.injectiveHullDual_isEquivalence`, `Dualizing.injectiveHullDual_preservesFiniteColimits`, `Dualizing.injectiveHullDual_preservesFiniteLimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
