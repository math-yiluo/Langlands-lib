# Forgetting scalars commutes with higher direct images

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModulePushforwardComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `u : D ⥤ C` be a continuous functor between small sites (objects and morphisms in one universe `u`), `OC`, `OD` sheaves of rings on them and `φ : OD ⟶ u_* OC`. `rightDerivedPushforwardToSheafIso` gives, for every `p`, a natural isomorphism `(SheafOfModules.pushforward φ).rightDerived p ⋙ toSheaf ≅ toSheaf ⋙ (u.sheafPushforwardContinuous AddCommGrpCat J K).rightDerived p`: the underlying abelian sheaf of the `p`-th higher direct image of a sheaf of modules is the `p`-th higher direct image of its underlying abelian sheaf.

It is the composite of two isomorphisms. The first commutes the exact functor `toSheaf` past right derivation, using `pushforwardCompToSheafIso`: pushing forward and forgetting is forgetting and pushing forward (`Iso.refl`). The second, `toSheafCompRightDerivedIso`, is the degree-`p` component of `deltaIso : toSheafDelta ≅ compositeDelta`, an isomorphism of cohomological δ-functors on `SheafOfModules OC` (Tag 010U). Here `toSheafDelta` is the δ-functor of higher direct images of abelian sheaves precomposed with `toSheaf`, and `compositeDelta` is the right derived δ-functor of `toSheaf ⋙ u_*`. Both are universal (`isUniversal_toSheafDelta`, `isUniversal_compositeDelta`, by Tag 010T), the first because `R^(q+1)` of the abelian direct image kills the underlying abelian sheaf of an injective sheaf of modules, a result of another file. `deltaIso` is the unique extension of `deltaZeroIso`, the identification of both degree-zero functors with the underived direct image.

The module docstring also announces a description of the comparison in degree zero and a version for sites whose objects need not be small; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 11.2.3 | `pushforwardCompToSheafIso` | special case |
| SGA | 4 IV 13.2.3 | `pushforwardCompToSheafIso` | partial |
| SGA | 4 XII 3.1 | `toSheafDelta` | special case |
| EGA | 0 12.2.1 | `rightDerivedPushforwardToSheafIso` | partial |
| SGA | 4 XII 3.1 | `toSheafDelta` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/ModulePushforwardComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 11 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
