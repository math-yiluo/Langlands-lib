# Monomorphisms from subsheaf inclusions

Module `StacksFrontier.AlgebraicGeometry.Modules.SubobjectSubmodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a submodule N of a sheaf of modules M, `SheafOfModules.Submodule.mono_ι` records that the inclusion N ⟶ M is monic. `mono_of_mono_sheafOfModules` transports monicity of a morphism in the sheaf-module category to the scheme-module category using the same cancellation law. Consequently `mono_submodule_ι` gives monicity of the inclusion of an 𝒪_X-submodule. The correspondence between subsheaves and categorical subobjects, and the other results that the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/SubobjectSubmodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 76 declarations of the source file 3 are kept. The 73 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
