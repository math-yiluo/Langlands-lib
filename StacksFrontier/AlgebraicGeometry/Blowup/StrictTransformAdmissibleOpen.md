# Strict transforms over an open disjoint from the centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformAdmissibleOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S`, an ideal sheaf `I` on `S` and a module `F` on `X`, `isFiniteType_strictTransformSheaf` preserves finite type: pullback preserves it and the strict transform is a quotient.

Let `U ⊆ S` be open and disjoint from the support of the centre. On the inverse image of `U` in the base change of the blowup, `isIso_pullback_π_strictTransformSheaf_of_disjoint_support` makes the quotient from the pullback module to the strict transform invertible. Indeed that open misses the support of every section being divided out.

If `F` is finitely presented after restriction over `U`, `isFinitePresentation_strictTransformSheaf_on_admissible_open` transports this property first by pullback and then by the isomorphism. If `F` is quasi-coherent and flat over `U`, `isFlatOver_strictTransformSheaf_on_admissible_open` gives flatness of the strict transform over the inverse image of `U` in the blowup, by stability of flatness under base change and transport through the same isomorphism. The latter two conclusions are local over the indicated open; they do not establish flattening over the exceptional locus.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformAdmissibleOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
