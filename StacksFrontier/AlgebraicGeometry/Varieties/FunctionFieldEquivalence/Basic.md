# Dominant morphisms and generic points

Module `StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dominant morphism f : X → Y of schemes with irreducible underlying spaces, `map_genericPoint_of_isDominant` identifies the image of the generic point of X with the generic point of Y. By continuity the image of the generic point of X is a generic point of the closure of the image of f, which is all of Y since f is dominant; uniqueness of generic points identifies it.

The module docstring also announces results on dense opens, on the stalk of the spectrum of a field and on partial maps out of the generic stalk; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Varieties/FunctionFieldEquivalence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.fieldBaseStalkAlgebraMap_surjective`, `AlgebraicGeometry.genericPoint_mem_of_dense`, `AlgebraicGeometry.partialMap_fromFunctionField_comp`, `AlgebraicGeometry.primeSpectrum_toStalk_congr`, `AlgebraicGeometry.specMap_fromSpecStalk_eq_of_heq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
