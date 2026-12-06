# Spreading flatness of a closed subscheme around a point

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.FlatnessSpreadOut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_mem_flat_subschemeι_comap` (the flatness half of Tag 063W): for f : X → S and the closed immersion of T both locally of finite presentation, if T is flat over S at a point x, there is an open V ∋ x of X such that the restriction of T to any open U ≤ V is flat over S. The flat locus of the composite T → S is open in T (Tag 0399) and is the trace of an open V of X, since T → X is an embedding. The subscheme of the restricted ideal sheaf maps into T by an open immersion (`isOpenImmersion_subschemeMap_comap`), landing in the flat locus over U ≤ V, and precomposing with an open immersion preserves flatness of stalk maps (`flat_stalkMap_comp_of_isOpenImmersion`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/FlatnessSpreadOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
