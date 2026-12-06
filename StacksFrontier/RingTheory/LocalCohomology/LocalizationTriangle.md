# Congruence for induced maps of mapping cones

Module `StacksFrontier.RingTheory.LocalCohomology.LocalizationTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`mappingCone_map_congr`: for cochain complexes over a preadditive category with binary biproducts, the map `CochainComplex.mappingCone.map φ₁ φ₂ a b comm` of mapping cones induced by a commutative square depends only on the square: replacing `a` and `b` by equal maps `a'` and `b'` gives the same map. The proof is by substitution. The module docstring describes the construction of the affine localization triangle of Stacks 0DWR; that construction is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/LocalizationTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 1 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
