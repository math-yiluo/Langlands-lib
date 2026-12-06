# Multiplication in the extended integer grading

Module `StacksFrontier.AlgebraicGeometry.Divisors.ProjClosedSubschemeKernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring, `mul_mem_integerGrading` says that a degree-`k` element times an element in degree `j` of the extension of the grading to the integers lies in degree `k+j`. When `j` is nonnegative this is multiplication in the original grading. When `j` is negative the second factor is zero, because the new negative-degree pieces are zero.

This is a graded-ring calculation used for twisting sheaves on Proj; it uses the imported `integerGrading` of the Proj twisting-sheaf construction, a constant distinct from, though defined like, another copy in the library. The multiplication morphisms between twisting sheaves and the degreewise kernel criterion for the ideal of a closed subscheme of Proj, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/ProjClosedSubschemeKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
