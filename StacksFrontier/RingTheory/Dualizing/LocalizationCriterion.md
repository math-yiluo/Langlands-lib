# Detecting a dualizing complex on a principal-open cover

Module `StacksFrontier.RingTheory.Dualizing.LocalizationCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative Noetherian ring, `K ∈ D(A)`, and `f i ∈ A` a family generating the unit ideal. `isDualizingComplex_of_localizations` proves that `K` is dualizing if each derived localization `K_{f i}` is dualizing over `A_{f i}`. The family need not be presented as finite. The proof needs finiteness of the cohomology, finite injective dimension, and the homothety quasi-isomorphism, not just boundedness of `K`.

The derived internal Hom is compared with the Hom complex into a bounded-below injective model; `localizationAwayDerivedInternalHomIso` uses flat localization for a pseudo-coherent source and a bounded-below target. Cohomology vanishing can therefore be checked on the principal opens. `hasFiniteInjectiveDimension_of_localizations` uses local bounds and vanishing against cyclic modules to obtain a global bound. A principal-open finite subcover provides the uniform bounds.

For homothety, the local quasi-isomorphisms imply vanishing of endomorphism-complex cohomology outside degree zero. In degree zero the resulting localized endomorphism modules are free of rank one. `bijective_algebraMap_of_localizations` upgrades the localized rank-one assertions to bijectivity of the scalar maps and detects their bijectivity globally. The degree-zero comparison with endomorphisms of the derived object yields the rank-one assertion used by `isDualizingComplex_of_localizations_of_rankOne`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7H](https://stacks.math.columbia.edu/tag/0A7H) | `isDualizingComplex_of_localizations` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalizationCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
