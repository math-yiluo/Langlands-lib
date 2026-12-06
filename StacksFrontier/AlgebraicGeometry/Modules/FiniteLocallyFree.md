# Local generators of finite locally free sheaves

Module `StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For module sheaves on a ringed site, `IsFiniteLocallyFree` is a spelling of the canonical condition that a cover carries finite free generating data. The file obtains local freeness (`instIsLocallyFree`) and finite type (`isFiniteType`) from these data. Finite presentation (`isFinitePresentation`) follows by using the free local generators as the presentation with zero relations.

The construction `localGeneratorsDataOfIsIso` transports local generators along a sheaf isomorphism, preserving their index types. The accompanying lemmas preserve the freeness and finiteness conditions on the data, giving `IsFiniteLocallyFree.of_iso`. There is also a finite-locally-free instance for a free sheaf on a finite type (`instIsFiniteLocallyFreeFree`). The combined statement for a sheaf of modules on a scheme and the equivalences for modules over a ring mentioned in the module docstring are not results of this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FiniteLocallyFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 12 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.FiniteLocallyFree.flat_of_free_localizedModule`, `Stacks.FiniteLocallyFree.isLocallyFree_isFiniteType_isFinitePresentation`, `Stacks.FiniteLocallyFree.module_tfae`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
