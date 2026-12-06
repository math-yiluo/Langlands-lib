# Transport of strict perfectness along a unit-preserving functor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.Functoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R`, `S` be sheaves of rings (sections in one universe `w`) on sites admitting sheafification of abelian groups with `WEqualsLocallyBijective`, and let `F` be an additive functor from `R`-modules to `S`-modules that preserves finite colimits, with an isomorphism `e : F.obj (unit R) ≅ unit S`. The theorem `isDirectSummandOfFiniteFree_map` says that `F` preserves `IsDirectSummandOfFiniteFree`: it transports the finite free module through `mapFreeIso` and applies the functor to the two maps of the retraction. Applying this degreewise, and using preservation of zero objects to keep finite support, gives `isStrictlyPerfect_map` for the degreewise image of a strictly perfect complex.

The module docstring also announces that strict perfectness is stable under shifts; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/Functoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `SheafOfModules.isStrictlyPerfect_shift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
