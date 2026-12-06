# Admissibility and orthogonal decompositions

Module `StacksFrontier.CategoryTheory.Triangulated.AdmissibleSubcategories`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be a pretriangulated category. For a property A of objects of C, `IsRightAdmissible` requires A to be closed under isomorphisms and triangulated, with a right adjoint to its inclusion `A.ι`; `IsLeftAdmissible` asks the same with a left adjoint. Over any category with zero morphisms, both orthogonals Aᗮ and ᗮA are stable under retracts (`isStableUnderRetracts_rightOrthogonal_and_leftOrthogonal`).

For a shift-stable A, `isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated` characterizes existence of the right adjoint of `A.ι` by distinguished triangles A' → X → B' → A'⟦1⟧ with A' ∈ A and B' ∈ Aᗮ for every X, that is `A ⋆ Aᗮ = ⊤`; when this holds, A is saturated and `A.isoClosure = ᗮ(Aᗮ)`. Dually, `isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated` characterizes the left adjoint of `B.ι` by `ᗮB ⋆ B = ⊤`, and then `B.isoClosure = (ᗮB)ᗮ`. The unit or counit supplies one direction; exactness of Hom on triangles gives universal arrows for the converse. No octahedron axiom is used.

For C triangulated (`IsTriangulated C`, the octahedron axiom) and isomorphism-closed, shift-stable A, B, `tfae_isRightAdmissible_isLeftAdmissible_extensionProduct_and_isEquivalence_ι_comp` proves the equivalence of three conditions: A is right admissible and B = Aᗮ; B is left admissible and A = ᗮB; A ≤ ᗮB and `A ⋆ B = ⊤`. Under the last, for every localization L of C at `B.trW` the composite `A.ι ⋙ L` is an equivalence and `A.ι` has a right adjoint of the form `L ⋙ G`; dually for localizations at `A.trW`, with `B.ι` and a left adjoint. The triangles give essential surjectivity after localization; orthogonality makes the localization fully faithful on the complementary subcategory.

The module docstring also announces results on the orthogonals as triangulated subcategories and on extension products as triangulated subcategories, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FXD](https://stacks.math.columbia.edu/tag/0FXD) | `IsRightAdmissible` |  |
| [0FXD](https://stacks.math.columbia.edu/tag/0FXD) | `IsLeftAdmissible` |  |
| [0CQS](https://stacks.math.columbia.edu/tag/0CQS) | `isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated` |  |
| [0CQT](https://stacks.math.columbia.edu/tag/0CQT) | `isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated` |  |
| [0H0P](https://stacks.math.columbia.edu/tag/0H0P) | `tfae_isRightAdmissible_isLeftAdmissible_extensionProduct_and_isEquivalence_ι_comp` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 4.2.3 | `isEquivalence_ι_comp` | (b), special case |
| SGA | 4½ Etat_0 4.2.3 | `isEquivalence_ι_comp'` | (b), special case |
| SGA | 4½ Etat_0 2.6.6 | `tfae_isRightAdmissible_isLeftAdmissible_extensionProduct_and_isEquivalence_ι_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/AdmissibleSubcategories.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 66 declarations of the source file 42 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
