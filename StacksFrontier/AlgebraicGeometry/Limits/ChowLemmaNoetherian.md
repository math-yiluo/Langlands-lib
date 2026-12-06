# Chow modifications over a Noetherian base with projective charts

Module `StacksFrontier.AlgebraicGeometry.Limits.ChowLemmaNoetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The proposition `HasChowModificationIsoOnDenseOpen` asks for a proper surjective modification embedded by an immersion in a projective space over the base and invertible over a dense open of the original scheme. The condition `AffineImmersionIntoProjectiveSpace` on a base S asks that every affine scheme locally of finite type over S immerse into a projective space over S, over S. The theorem `hasChowModificationIsoOnDenseOpen_of_affineImmersion` proves the conclusion for a quasi-compact separated morphism locally of finite type over a Noetherian scheme satisfying that condition.

The dense open is the intersection of a finite affine open cover of the source whose members contain every generic point. Each member immerses into a projective space over the base by the hypothesis; such immersions are packaged as `ProjectiveSpaceOverFactor`. The lemma `exists_projectiveFactorProduct` uses Segre embeddings, one step at a time by `exists_isClosedImmersion_pullback_projectiveSpaceOver`, to produce a scheme projective over the base that receives an immersion compatible with all the factors. `isSchemeTheoreticallyDominant_toImage_of_isImmersion` shows that a quasi-compact immersion is scheme-theoretically dominant onto its scheme-theoretic image; the image of the dense open supplies proper charts over the members of the cover, which glue to the modification. The hypothesis `AffineImmersionIntoProjectiveSpace` is an input here, not proved for an arbitrary Noetherian base. The implication to the weaker form of Chow's conclusion and the derivation of the hypothesis from the ample-sheaf gap, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ChowLemmaNoetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.HasChowModificationIsoOnDenseOpen.hasChowModification`, `AlgebraicGeometry.affineImmersionIntoProjectiveSpace_of_immersionTwistGap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
