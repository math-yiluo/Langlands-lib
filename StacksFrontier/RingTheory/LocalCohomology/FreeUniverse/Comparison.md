# Natural Čech comparison for local cohomology of modules

Module `StacksFrontier.RingTheory.LocalCohomology.FreeUniverse.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R` let `I` be a finitely generated ideal with `Ideal.span (Set.range f) = I` for a finite family `f : Fin r → R`. `localCohomologyIsoCechShrink` identifies the local cohomology `RΓ_{V(I)}(M[0])` with the small augmented Čech object `C^•(f; M)` in `D(R)`, naturally in the `R`-module `M`. The module universe is independent of the ring universe, and only modules placed in degree zero are compared, not arbitrary derived inputs.

`localCohomologyCounitShrink` is the adjunction counit to `M[0]`. The Čech augmentation to `M[0]` has the same universal property on derived objects with `I`-power-torsion cohomology, and both sources lie in that subcategory. `cechComparisonHomShrink` and `cechComparisonInvShrink` are the unique factorizations of the counit through the augmentation and of the augmentation through the counit. The same uniqueness gives their inverse identities and naturality, and ensures the isomorphism commutes with the maps to `M[0]`. See [Stacks 0A6Q](https://stacks.math.columbia.edu/tag/0A6Q) and [0A6R](https://stacks.math.columbia.edu/tag/0A6R).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/FreeUniverse/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.localCohomologyIsoCechShrink_hom_app_comp_augmentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
