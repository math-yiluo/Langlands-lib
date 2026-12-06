# Postcomposition on the sheaf of homomorphisms

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomPostcomposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a sheaf of commutative rings on a topological space and F, G, G′ sheaves of 𝒪-modules. Given u : G ⟶ G′ and two models H and H′ of the internal hom for (F, G) and (F, G′), `SheafHom.postcomp` gives a morphism H ⟶ H′. On an open U it sends the map F|_U ⟶ G|_U representing a section to its composite with u|_U.

`SheafHom.isPostcomp_postcomp` verifies that description and `SheafHom.eq_of_isPostcomp` proves uniqueness because the identifications on sections are bijective. The construction is compatible with restriction by `Stacks.SheafOfModules.restrictOverHom_comp_right` and with scalars by `Stacks.SheafOfModules.overSmul_comp`. The lemmas `SheafHom.postcomp_id` and `SheafHom.postcomp_comp` give identity and composition in the target variable.

`SheafHom.objIso` canonically identifies two models of the internal hom for the same pair. Its forward and inverse maps both act on sections by postcomposing with the identity on G, and the composition and identity laws prove they are inverse.

The construction uses the defining data of the models of `SheafHom` on opens, not a particular realization. The space, the rings and the modules all live in one universe. See Stacks Project Tag 01CO.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomPostcomposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `SheafHom.eq_postcomp_of_isPostcomp`, `SheafHom.postcomp_id_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
