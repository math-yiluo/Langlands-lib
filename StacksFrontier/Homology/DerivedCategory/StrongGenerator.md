# Morphisms out of the regular module in one degree

Module `StacksFrontier.Homology.DerivedCategory.StrongGenerator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring `R`, `StrongGeneration.chainMap_from_single_eq_zero` says that a chain map from the regular left `R`-module concentrated in degree `p`, zero on degree-`p` cohomology, is zero in the homotopy category. Its component lands in cycles and has zero image in cohomology, so projectivity of `R` (`projective_R`) lifts it through the preceding differential to a nullhomotopy.

`derived_single_map_eq_zero` gives the corresponding result for a morphism into any object in any chosen model of `D(R)`. The single-term complex is K-projective, so the morphism has a chain-map representative to which the same argument applies.

All three lemmas are private. The module docstring announces results on ghost maps, strong generation of the perfect derived category and regular rings; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/StrongGenerator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 3 are kept. The 44 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
