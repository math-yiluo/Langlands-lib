# Restriction of the adjunction over a pushed-forward ring

Module `StacksFrontier.AlgebraicGeometry.AffineQcohRestriction.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S, an open V in S and U = f⁻¹V, `resPushforwardRing` is the direct image of 𝒪_U along f|U. The map `restrictCompareRing` identifies this ring with the restriction of f_*𝒪_X to V by comparing opens in U and X; `restrictCompareRing_eq_eqToHom` shows it is the transport along the equality of the two rings. `toResPushforwardRing` gives the ring map in the other site direction. The associated functor restricting modules to V has a right adjoint by `restrictCompareAdjunction`.

The direct-image comparison `rightSquare` follows from equality of the two composite inverse-image maps on opens (`opensMapComp_eq`) and compatibility of the ring maps. Since the corresponding squares of right adjoints commute, so do those of the left adjoints, which gives `leftSquare`: restriction to V followed by the left adjoint `pullbackModules` at f|U is isomorphic to `pullbackModules` at f followed by restriction to U. These constructions do not require f to be affine. The coherence conditions all come from lemmas, in `Stacks.CategoryTheory`, on a functor out of a thin category: any two composites of its images between the same objects agree (`map_comp_eq_map_comp` and its variants `map_eq_map_comp`, `map_comp_id_comp_eq`, `map_comp_comp_eq_id`), with `fullSubcategory_eqToHom_hom_app` and `eqToHom_op_comp_app` computing components of `eqToHom`. The equivalence of Tag 01SB is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineQcohRestriction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
