# Inverse adjuncts for a composite adjunction

Module `StacksFrontier.CategoryTheory.Sites.Modules.Localization.InverseImageComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.Adjunction.comp_homEquiv_symm_apply`: for adjunctions F ⊣ G and H ⊣ I, the inverse adjunct of a morphism A → G(I(B)) under the composite adjunction is computed in two steps. First transpose to F(A) → I(B), then transpose to H(F(A)) → B. This follows from the composition law for the adjunction hom-set equivalences. The module docstring also announces comparisons of cartesian monoidal structures, of inverse images of sheaves of rings, and of structure maps of composite morphisms of ringed topoi; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/Localization/InverseImageComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedToposHom.comp_fSharpInverseImage_forget`, `CategoryTheory.Adjunction.comp_homEquiv_symm_comp`, `CategoryTheory.toOverIsoOfCartesianMonoidalCategory`, `CategoryTheory.toOverIsoOfCartesianMonoidalCategory_hom_app_left`, `Stacks.Sheaves.ToposPushforward.inverseImageCommRingIsoOfToposIso_existsUnique`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
