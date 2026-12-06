# Lifting regular generators from a quasi-regular fibre immersion

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.FibreDictionary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_mem_stalkIdeal_isRegular_quotient`: let f : X → S be locally of finite type and T a closed subscheme whose fibre immersion over f x is quasi-regular near the point x of T. Then the ideal of T in 𝒪_{X,x} contains a finite family whose images in the quotient of 𝒪_{X,x} by the extended maximal ideal of 𝒪_{S,f x} form a regular sequence, and the family generates the ideal of T modulo that extended ideal, not necessarily in 𝒪_{X,x} itself.

The fibre is locally Noetherian, and `exists_span_eq_stalkIdeal_of_isOpenImmersion` gives quasi-regular generators of the fibre's ideal in its local ring; lying in the maximal ideal, they form a regular sequence. That local ring is the quotient above, so the generators lift to the ideal of T. The file also proves transport of the ideal cut out in a local ring along an equality of points (`stalkIdeal_congr`) and that this ideal is proper at a point of the support (`stalkIdeal_ne_top`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/FibreDictionary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
