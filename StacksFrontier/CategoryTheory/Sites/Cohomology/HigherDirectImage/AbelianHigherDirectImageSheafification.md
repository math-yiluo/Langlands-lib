# Higher direct images by sheafifying object cohomology

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AbelianHigherDirectImageSheafification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let u : D → C be a continuous functor of sites and A an abelian category with sheafification on both sites. `pushforwardCohomologyPresheaf` is the additive functor sending a sheaf F on C to the presheaf V ↦ F(u(V)) on D, and `pushforwardCohomologyPresheafCompSheafification` identifies its composite with sheafification with the direct image, the counit of sheafification being invertible on sheaves. `preservesHomology_presheafToSheaf`: sheafification preserves homology, being left exact and a left adjoint.

Assuming enough injectives in sheaves on C, `rightDerivedPushforwardIso` gives, for every p, a natural isomorphism from the pth higher direct image to the pth right derived functor of `pushforwardCohomologyPresheaf` followed by sheafification; sheafification, being exact, is pulled out of the right derived functor. `pushforwardCohomologyPresheafEvaluationIso` identifies the pth right derived functor of F ↦ F(u(V)) with the value at V of that derived presheaf, evaluation being exact; so the presheaf is V ↦ Hᵖ(u(V), F). This is the abelian-sheaf form of Tag 072W. The module docstring also announces vanishing results for higher cohomology presheaves and higher direct images; they are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 VIII 5.1 | `pushforwardCohomologyPresheafCompSheafification` | q = 0 |
| EGA | 0 12.2.1 | `rightDerivedPushforwardIso` | more general |
| SGA | 4 V 5.1 | `rightDerivedPushforwardIso` | Clause 1), special case |
| SGA | 4 VIII 5.1 | `rightDerivedPushforwardIso` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/AbelianHigherDirectImageSheafification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SheafifiedHigherDirectImage.isZero_rightDerived_identity_obj`, `Stacks.Cohomology.SheafifiedHigherDirectImage.isZero_rightDerived_pushforward_of_cohomologyPresheafIso`, `Stacks.Cohomology.SheafifiedHigherDirectImage.isZero_sheafify_rightDerived_sheafToPresheaf`, `Stacks.Cohomology.SheafifiedHigherDirectImage.pushforwardCohomologyPresheaf_comp_evaluation`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
