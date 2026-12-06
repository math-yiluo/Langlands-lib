# The ideal sheaf inclusion is monic

Module `StacksFrontier.AlgebraicGeometry.Conormal.RestrictIdealSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism j of ringed spaces, `mono_idealSheafι` states that the natural inclusion of its kernel ideal sheaf is a monomorphism of module sheaves. This map is the kernel inclusion of the structure-sheaf module map. The statement does not require j to be a closed immersion. The module docstring announces that the ideal sheaf and the conormal sheaf are local on the ambient space; those identifications are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Conormal/RestrictIdealSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
