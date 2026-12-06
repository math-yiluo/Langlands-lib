# Transporting sectionwise isomorphisms under open restriction

Module `StacksFrontier.AlgebraicGeometry.IntegralReduction.Transport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For opens V ≤ U of a scheme X, `ι_image_preimage_eq`: the image under the inclusion of U of the preimage of V is V again. For a morphism φ : M ⟶ N of modules on X, `isIso_restrictFunctor_map_of_forall_app`: if φ is invertible on sections over every open contained in U, then its restriction `(Scheme.Modules.restrictFunctor U.ι).map φ` is an isomorphism. Conversely, `isIso_app_of_isIso_restrictFunctor_map`: if the restriction is an isomorphism, φ is invertible on sections over every open V ≤ U. Both use the componentwise criterion for isomorphisms of modules, the sections of the restriction over an open of U being the sections of M over its image in X.

The equivalence and the transport through a direct image that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IntegralReduction/Transport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Tag01YEIntegralReduction.isIso_restrictFunctor_map_iff_forall_app`, `Stacks.AlgebraicGeometry.Tag01YEIntegralReduction.isIso_restrictFunctor_map_pushforward`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
