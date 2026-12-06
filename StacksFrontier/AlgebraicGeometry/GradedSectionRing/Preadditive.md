# Monoidality of module sheafification

Module `StacksFrontier.AlgebraicGeometry.GradedSectionRing.Preadditive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a presheaf of commutative rings on a site whose underlying ring presheaf is a sheaf. Assume weak sheafification of abelian groups and that the weak equivalences are the locally bijective maps. `Stacks.SheafOfModules.sheafifyFunctor_monoidal` makes module sheafification monoidal for the monoidal structure `Stacks.SheafOfModules.monoidalCategory` on sheaves of modules. The instance is the monoidal functor structure furnished by monoidal localization at local isomorphisms, via the sheafification unit comparison. The biadditivity of the tensor product and the general criterion for it, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedSectionRing/Preadditive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `CategoryTheory.monoidalPreadditive_of_additiveSection`, `CategoryTheory.tensorLeftIsoOfAdditiveSection`, `CategoryTheory.tensorLeft_additive_of_additiveSection`, `CategoryTheory.tensorRightIsoOfAdditiveSection`, `CategoryTheory.tensorRight_additive_of_additiveSection`, `PresheafOfModules.monoidalPreadditive`, `Stacks.SheafOfModules.monoidalPreadditive`, `Stacks.SheafOfModules.sheafifyFunctor_additive`, `Stacks.SheafOfModules.sheafifySection`.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
