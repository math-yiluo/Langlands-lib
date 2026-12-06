# Module sheaves on an iterated slice

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IteratedSlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on (C,J) and `f : V ⟶ U` an arrow. The functor from C/V to (C/U)/(`Over.mk f`) is continuous for the slice topologies (`isContinuous_iteratedSliceBackward`). The structure sheaves agree under this functor, so pushforward with the identity ring map gives the additive transport `Stacks.SheafOfModules.sliceBackward R f` from module sheaves on the iterated slice to C/V.

`sliceBackwardIso` identifies restriction from C/U to the iterated slice (`overFunctor (R.over U) (Over.mk f)`) followed by this transport with restriction along f (`overMap R f`); the comparison is the identity because both functors are definitionally equal. Applying the degreewise composition comparison for additive functors gives `sliceBackwardComplexIso` on integer-indexed cochain complexes. The analogous comparison for restriction from C via C/U to C/V is `overFunctorMapComplexIso`. The module docstring also announces the comparison as an equality of functors; that is not in this file.

[Stacks Project, Tag 08FP](https://stacks.math.columbia.edu/tag/08FP) uses this comparison; the file does not prove that tag.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/IteratedSlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.overFunctor_comp_sliceBackward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
