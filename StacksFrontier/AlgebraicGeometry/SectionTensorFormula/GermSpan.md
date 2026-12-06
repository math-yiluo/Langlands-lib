# Transporting generators by tensoring with a nonvanishing section

Module `StacksFrontier.AlgebraicGeometry.SectionTensorFormula.GermSpan`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a scheme X, a global section n of an `𝒪_X`-module G gives a morphism `mulSec F G n : F ⟶ F ⊗ G` (`mulPre` on presheaves), locally sending a section to its tensor with the restriction of n. If G is invertible and n does not vanish at x, the map is surjective on the stalk at x (`surjStalk_mulSec`). The proof lifts germs of F ⊗ G to the stalk of the sectionwise tensor presheaf, from which the comparison is surjective on stalks (`surjective_pstalkHom_toTensorSection`), and uses that the germ of n generates the invertible stalk of G.

Consequently (`span_germ_tensorSection_eq_top`), a family of sections over a neighborhood of x whose germs span F_x gives, after tensoring with n, a family whose germs span (F ⊗ G)_x; spans are over the stalk of the structure sheaf. The file also gives the general span transport for any morphism surjective on the stalk (`span_transport`). The module docstring also lists the special case of global sections of F, which is not in the file.

## References

Stacks Project, Tag 01PW, Tag 01CB, Tag 01CA, and Tag 01AN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionTensorFormula/GermSpan.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SectionTensorFormula.mulSec_app_top`, `Stacks.SectionTensorFormula.resTop_top`, `Stacks.SectionTensorFormula.span_Γgerm_tensorSection_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
