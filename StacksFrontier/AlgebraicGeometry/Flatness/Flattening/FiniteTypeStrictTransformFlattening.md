# Flattening the strict transform of a finite-type morphism

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FiniteTypeStrictTransformFlattening`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.exists_isAdmissibleBlowup_flat_strictTransform_of_locallyOfFiniteType` is the flatness assertion of Tag 081R: let S be quasi-compact and quasi-separated, f : X → S locally of finite type, quasi-compact and quasi-separated, and U ⊆ S a quasi-compact open such that the restriction of f over U is flat and locally of finite presentation. Then there is an ideal sheaf I on S, finitely presented and with support disjoint from U, so that the blowup of S in I is U-admissible, along which the strict transform of X is flat over the blowup. The finite presentation of the strict transform, also part of Tag 081R, is not asserted.

The proof factors f as a closed immersion i : X → X' followed by p : X' → S of finite presentation (imported) and applies the imported module form of Tag 0815 to F = i_* 𝒪_X on X'. Its hypotheses over U come from the two lemmas of the file, for a closed immersion i and any p:

- `isFinitePresentation_pullback_pushforward_unit_of_isClosedImmersion`: if p is locally of finite presentation and (i ≫ p) restricted over U is locally of finite presentation, then i_* 𝒪_X is of finite presentation on p⁻¹(U);
- `isFlatOver_pullback_pushforward_unit_of_isClosedImmersion`: if (i ≫ p) restricted over U is flat, then i_* 𝒪_X restricted to p⁻¹(U) is flat over U.

The strict transform of i_* 𝒪_X is the direct image of the strict transform of 𝒪_X along the base change of i, so flatness passes to the strict transform of 𝒪_X over the blowup, which is flatness of the strict transform of X.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FiniteTypeStrictTransformFlattening.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
