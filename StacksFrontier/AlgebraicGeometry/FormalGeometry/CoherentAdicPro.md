# The category of quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicPro`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `AlgebraicGeometry.Scheme.QuasicoherentModules X` denotes the full subcategory of 𝒪_X-modules whose objects are quasi-coherent. Its morphisms are the same module maps as in the ambient category. The functor from coherent adic systems to pro-objects of this category and its full faithfulness, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicPro.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 66 declarations of the source file 1 are kept. The 65 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
