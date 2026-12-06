# Extension of scalars for pullback stalks

Module `StacksFrontier.AlgebraicGeometry.PullbackTensorIso.PullbackStalkTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f of ringed spaces and a source point x, the map of stalk rings at f(x) and x defines extension of scalars (`commStalkRingMap`, `stalkExtendScalars`). The file transports this functor and its adjunction with restriction of scalars (`stalkExtendScalarsAdj`) across the comparison of stalk-ring conventions.

`pullbackStalkTensorIso` identifies the stalk of a pulled-back module sheaf with that scalar extension of the original stalk, naturally in the sheaf. The inverse takes the image of a germ under the adjunction unit to the germ of the pulled-back section (`pullbackStalkTensorIso_inv_app_unit`). The docstrings describe this unit as `n ↦ 1 ⊗ n` for a module structure that the file does not hold; no such lemma is stated here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensorIso/PullbackStalkTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.PullbackTensorIso.commStalkModule`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
