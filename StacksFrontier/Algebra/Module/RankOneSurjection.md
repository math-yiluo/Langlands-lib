# Surjections out of a free module of rank one

Module `StacksFrontier.Algebra.Module.RankOneSurjection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative domain R, `bijective_of_surjective_of_finrank_eq_one` shows that a surjective linear map from a free module of rank one to a nonzero torsion-free module is bijective. A basis vector must have nonzero image by surjectivity. If the image of a scalar multiple of that basis vector vanishes, torsion freeness forces the scalar to vanish. This gives injectivity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/RankOneSurjection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
