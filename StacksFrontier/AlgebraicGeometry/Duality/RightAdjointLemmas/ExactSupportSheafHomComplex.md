# Internal Hom complexes and pushforward from exact support

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.ExactSupportSheafHomComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z ⟶ X be a closed quotient morphism of ringed spaces. The structure `PushforwardInternalHom` holds an underived isomorphism

𝓗om_X(i_* N, F) ≅ i_* 𝓗om_Z(N, ℰom(𝒪_Z, F)),

of functors in F, with ℰom(𝒪_Z, −) sheaf Hom with exact support, together with its naturality in N as precomposition on internal Hom sheaves (`internalHomPrecomp`); `natural_inv` gives the same for the inverse. The file uses it as input, rather than deriving it.

For complexes M on Z and I on X, `pushforwardSheafHomComplexIso` identifies the pushforward of the internal Hom complex from M to termwise ℰom(𝒪_Z, I) with the internal Hom complex from i_* M to I. It uses realizations of these internal Hom complexes, which identify sections over each open with cochains between the restricted complexes.

- `sliceEquiv` turns the underived input into an additive bijection between morphisms on an open U of X and morphisms on its preimage `openPreimage U` in Z. Its inverse commutes with restriction and with scalars (`inv_app_app_restrict`, `inv_app_app_smul`).
- Applying the bijection componentwise gives `cochainEquiv`. Naturality in the underived source and target makes it commute with both contributions to the Hom differential (`cochainEquiv_δ`).
- The resulting isomorphism of complexes of sections defines `pushforwardSheafHomRealization`. A comparison of realizations, a parameter of type `SheafHomComplexComparison` whose canonical instance is `sheafHomComplexComparison`, identifies this realization with the canonical one. The section formulas specify the comparison on cochain components, and `SheafHomComplex.hom_ext_sections` determines a morphism by those sections.
- `pushforwardSheafHomComplexIso_natural_right` and its `pushforwardSheafHomComplexIso_natural_right_homMap` variant give naturality in I; `sheafHomComplexMap_eq_homMap` relates the two spellings of the induced maps.

This comparison is at the complex level. Naturality in the complex M, which the module docstring announces, is not in the file, and neither is any passage to derived sheaf Hom.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportSheafHomComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 53 declarations of the source file 44 are kept. The 9 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.PushforwardInternalHom.sliceEquiv_symm_val`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.PushforwardInternalHom.sliceEquiv_val`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.pushforwardSectionsIsoApp_hom_apply`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.pushforwardSectionsIso_comp_v`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.pushforwardSectionsIso_precomp_v`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.pushforwardSheafHomComplexIso_natural_left`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.pushforwardSheafHomComplexIso_natural_left_homMap`, `Stacks.SheafOfModules.InternalHom.internalHomPrecomp_val_app`, `Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor_map_val_app`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
