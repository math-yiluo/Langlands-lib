# Locally fractional sections of a module on an affine scheme

Module `StacksFrontier.RingTheory.LocalCohomology.LowDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring and `M` an `A`-module in a universe independent of that of `A`. `complementZeroLocus A I` is the open complement `Spec A ∖ V(I)` of the zero locus of an ideal. On an open of `Spec A`, `moduleSections M` is the `A`-submodule of families in the prime localizations of `M` that locally have a common fraction presentation (the predicate `moduleIsFractionPrelocal`, sheafified). `associatedAbPresheaf M` assembles them into a presheaf of abelian groups, which is a sheaf by `associatedAbPresheaf_isSheaf`, and `associatedAbPresheafMap` makes it functorial in the module.

`restrictFunctor` restricts sheaves of modules along an open immersion, with the section universe independent of the scheme universe. `complementGlobalSections` and `complementGlobalSectionsFunctor` give global sections on `Spec A ∖ V(I)` as an `A`-module, with scalars restricted along the canonical map from `A`. The comparisons with Mathlib's `tilde` and restriction in a common universe, announced in the module docstring, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/LowDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.associatedAbPresheaf_eq_tilde`, `Stacks.LocalCohomology.restrictFunctor_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
