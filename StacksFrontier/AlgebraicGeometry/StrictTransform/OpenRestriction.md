# Strict transforms under open restriction

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.OpenRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `(f : X ⟶ S, b : S' ⟶ S, E)` and `(f₂ : Y ⟶ T, b₂ : T' ⟶ T, E₂)` be data for strict transforms, and `j : Y ×_T T' ⟶ X ×_S S'` an open immersion between the two base changes such that the exceptional preimage on `Y ×_T T'` is the inverse image under `j` of the one on `X ×_S S'`. All results also assume that the inclusions of the two exceptional complements are quasi-compact.

- `Stacks.StrictTransform.ideal_comap_of_isOpenImmersion`: the inverse image under `j` of the defining ideal of the strict transform of `X` is that of `Y`. The proof compares the two ideals on each affine open through their description `ideal_eq` and `mem_supportedSectionsSubmodule_restrict_iff'`.
- `schemeRestrictIso`: the strict transform of `Y` is isomorphic to the pullback along `j` of the strict transform of `X`; `schemeRestrictIso_hom_snd` says that the isomorphism followed by the projection is the closed immersion of the strict transform of `Y`.
- `sheafRestrictIso`: given an isomorphism between the pullback of `F₂` to `Y ×_T T'` and the pullback along `j` of the pullback of `F` to `X ×_S S'`, the strict transform of `F₂` is isomorphic to `j^*` of the strict transform of `F`, as modules on the base change. It is `supportedQuotientRestrictIso`.
- `moduleRestrictIso`: the same comparison for the modules carried by the strict transforms themselves.
- `AlgebraicGeometry.Scheme.Modules.pullbackModuleIsoOfSquare`: for a commuting square `g ≫ i = i' ≫ h` and `F' ≅ h^*F`, an isomorphism `i'^*F' ≅ g^*(i^*F)`, built from the composition isomorphisms of pullback; it gives `moduleRestrictIso` from `sheafRestrictIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/OpenRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
