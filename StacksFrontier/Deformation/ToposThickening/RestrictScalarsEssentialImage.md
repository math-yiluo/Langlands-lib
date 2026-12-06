# The essential image of restriction of scalars

Module `StacksFrontier.Deformation.ToposThickening.RestrictScalarsEssentialImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally surjective map α:R→S of ring sheaves, `essImage_restrictScalars_iff` characterizes the essential image of restriction of scalars by annihilation by the sectionwise kernel of α. The implication from the essential image follows because the action factors through S; the converse, `essImage_restrictScalars_of_smul_eq_zero`, takes the descended S-module given by `descendModule`. This criterion concerns restriction of scalars, not the entire direct image functor of a closed immersion of ringed topoi.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Deformation/ToposThickening/RestrictScalarsEssentialImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
