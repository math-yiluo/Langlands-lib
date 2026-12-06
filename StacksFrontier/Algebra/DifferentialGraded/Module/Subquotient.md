# The differential graded quotient by the image

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Subquotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism f of right differential graded modules, `DifferentialGradedModule.Hom.range` is its image as a right submodule. Homogeneous components of an image element are images of the corresponding components of a preimage, and the differential preserves the image because the map is a chain map (`decompose_mem_range`, `d_mem_range`).

The quotient therefore inherits the grading decomposition and differential, yielding `Hom.cokernelObj`; its projection `Hom.cokernelπ` sends each element to its class and respects the right action, grading and differential. No universal property of the quotient is proved. The module docstring also describes the kernel of f as a DG module, with its inclusion, and the vanishing of the composites with f; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Subquotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 15 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
