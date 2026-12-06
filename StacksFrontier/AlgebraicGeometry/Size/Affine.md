# Bounding sections by a finite cover

Module `StacksFrontier.AlgebraicGeometry.Size.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restriction of sections of the structure sheaf to a finite open cover `V = ⨆ i ∈ s, U i` is injective by separatedness (`Scheme.sections_restrict_injective_of_iSup`). The cardinality of sections on the covered open is therefore bounded by the finite product of the cardinalities on the members (`Scheme.mk_sections_le_prod_of_iSup`). A separate cardinal estimate bounds a finite product by an infinite cardinal if each factor is bounded by that cardinal (`Cardinal.prod_le_of_le_of_aleph0_le`). The module docstring announces the computation of the size of an affine scheme, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Size/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.exists_finset_basicOpen_iSup_of_isAffine`, `AlgebraicGeometry.Scheme.mk_affineOpens_le_of_isAffine`, `AlgebraicGeometry.Scheme.mk_sections_basicOpen_le_of_isAffine`, `AlgebraicGeometry.Scheme.mk_sections_le_of_isAffine`, `AlgebraicGeometry.Scheme.size_of_isAffine`, `Cardinal.mk_le_of_isLocalization`, `Cardinal.mk_le_of_isLocalization_powers`, `Cardinal.mk_localization_powers_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
