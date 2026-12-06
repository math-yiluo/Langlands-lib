# Quasi-coherent cohomology as a derived object property

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.SupportedQuasiCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme Z, `derivedQuasiCoherent` is the property of an object of the derived category of sheaves of 𝒪_Z-modules that all its cohomology sheaves are quasi-coherent. It specializes the general constructor `DerivedCategoryB.derivedCategoryB` to quasi-coherence.

The model of the derived category is an instance argument `[HasDerivedCategory.{w} _]`, and the property imposes no support condition. The support constructions and triangulated-category results discussed in the module docstring are not developed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/SupportedQuasiCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 1 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
