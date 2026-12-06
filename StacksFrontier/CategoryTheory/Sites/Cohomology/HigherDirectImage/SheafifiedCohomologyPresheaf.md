# Sheafification ingredients for module direct images

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `u : D ⥤ C` be a continuous functor of sites, `O𝒞`, `O𝒟` sheaves of rings on `C` and `D`, and `φ : O𝒟 ⟶ u_* O𝒞`; the file's standing hypotheses include sheafification for abelian groups on both sites.

- `cohFunctor`: the functor `SheafOfModules O𝒞 ⥤ PresheafOfModules O𝒟.obj` that forgets the sheaf condition and pushes forward along `φ.hom`, sending `G` to `V ↦ G(u(V))` with scalars restricted along `φ`.
- `moduleSheafification`: sheafification of presheaves of `O𝒟`-modules, `PresheafOfModules.sheafification (𝟙 O𝒟.obj)`.
- `sheafification_additive`: this sheafification is additive, since it preserves the terminal object (hence zero morphisms) and binary coproducts (as a left adjoint), hence binary biproducts.
- `pushforward_iso_pushforwardForget_comp_sheafification`: `SheafOfModules.pushforward φ ≅ (pushforward φ ⋙ forget) ⋙ sheafification`, obtained by whiskering with the inverse of the counit of the sheafification adjunction, which is an isomorphism.

The comments at the head of the file describe the comparison of Tag 072W between higher direct images of sheaves of modules and the sheafified cohomology presheaf; that comparison is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 VI 3.1(b) | `cohFunctor` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 4 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 21 others belong to declarations left out.
