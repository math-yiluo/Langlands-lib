# Invertibility is invariant under isomorphism over the base

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ModifyingLocalRings.FibreProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For objects X and Y of the over-category of an arbitrary object T, `CategoryTheory.Over.isIso_hom_iff_isIso_hom_of_iso` shows that an isomorphism X ≅ Y over T preserves and reflects whether their structure morphisms are isomorphisms. The component morphism is invertible after forgetting to the original category, and the triangle over T identifies one structure morphism with its composite with the other.

The module docstring announces binary products in over-categories and iterated fibre products of schemes with their properties; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ModifyingLocalRings/FibreProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 1 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
