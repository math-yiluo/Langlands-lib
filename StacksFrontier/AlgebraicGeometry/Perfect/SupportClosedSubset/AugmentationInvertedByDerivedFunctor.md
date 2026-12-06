# K-injective resolutions and comparison of right derived functors

Module `StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_isKInjective_quasiIso` supplies a quasi-isomorphism from any complex in a Grothendieck abelian category to a K-injective complex. For an additive functor of abelian categories, `isIso_app_quotient_obj_of_isKInjective` assumes that every complex has such a resolution and shows that the comparison exhibiting a total right derived functor is invertible on K-injective complexes.

With a Grothendieck abelian source, `isTriangulated_of_isRightDerivedFunctor` proves that the total right derived functor is triangulated: represent a morphism on K-injective complexes and complete it to a triangle whose third term remains K-injective. With enough injectives in the source and a comparison invertible on K-injectives, `nonempty_obj_iso_rightDerivedFunctorPlus` identifies its value on a bounded-below object with that of the bounded-below right derived functor using an injective resolution. The module docstring also announces the results on the augmentation of the extended alternating Čech complex (Stacks 0G7M), which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/AugmentationInvertedByDerivedFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 4 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
