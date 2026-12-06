# Restriction and scalar multiplication for sheaf-hom sections

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomPrecomposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a sheaf of commutative rings on a topological space. For an open U, a section r of 𝒪 over U defines `Stacks.SheafOfModules.overSmul`, an endomorphism of the restricted module sheaf G|_U on the slice site. Its component on W ⊆ U multiplies by r restricted to W (`overSmul_app`), so the terminal component multiplies by r itself (`overSmul_app_top`). Commutativity makes those maps linear.

`Stacks.SheafOfModules.restrictOverHom` restricts a morphism F|_U ⟶ G|_U to any smaller open V. For a model of `SheafHom`, `SheafHom.sectionsEquiv_restrict` says that restricting a section restricts its corresponding morphism, and `SheafHom.sectionsEquiv_smul` says that multiplying a section by r postcomposes its corresponding morphism with `overSmul`. The proofs read the defining componentwise axioms as equalities of morphisms.

The module docstring also announces precomposition and its functoriality; the file supplies the restriction and scalar identities, not the precomposition map. The space, the rings and the modules all live in one universe. See Stacks Project Tag 01CO.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomPrecomposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `SheafHom.eq_of_isPrecomp`, `SheafHom.isPrecomp_precomp`, `SheafHom.precomp`, `SheafHom.precomp_comp`, `SheafHom.precomp_id`, `Stacks.SheafOfModules.overSectionsEquiv`, `Stacks.SheafOfModules.restrictOverHom_app`, `Stacks.SheafOfModules.restrictOverHom_comp_left`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
