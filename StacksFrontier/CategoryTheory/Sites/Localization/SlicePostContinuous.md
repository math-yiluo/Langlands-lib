# Continuity on slices

Module `StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `F : C ⥤ D` is continuous for topologies `J` on `C` and `K` on `D` and `X` is an object of `C`, `Functor.isContinuous_overPost` proves that `Over.post F : C/X ⥤ D/F(X)` is continuous for the slice topologies `J.over X` and `K.over (F.obj X)`, without assuming cocontinuity.

On small sites, a sheaf on the target slice is isomorphic, by `OverShriek.sheafUnitIso`, to the fibre of a map of sheaves over the sheafified representable `h_{F(X)}^#`. After restriction along `F`, the sheaf condition follows from the fibre gluing criterion `OverShriek.isSheaf_fiber`: the restricted sheaf is a sheaf and the restricted base is separated. The general case transports this argument through equivalent small models in a common enlarged universe.

References: Stacks Tags [00WV](https://stacks.math.columbia.edu/tag/00WV) and [00Y1](https://stacks.math.columbia.edu/tag/00Y1).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Localization/SlicePostContinuous.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
