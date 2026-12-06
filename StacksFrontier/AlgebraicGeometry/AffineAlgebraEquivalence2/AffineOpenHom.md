# Morphisms of schemes landing in an affine open

Module `StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.AffineOpenHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U be an affine open of a scheme Y. Morphisms c : Z ⟶ Y landing in U are determined by their ring maps `c.appLE U ⊤` : Γ(Y, U) ⟶ Γ(Z, ⊤) (`eq_of_appLE_eq`). Conversely `homOfAppLE` constructs such a morphism from any ring map of that form; `homOfAppLE_le_preimage` records that it lands in U, and `homOfAppLE_appLE` recovers the given ring map.

For any open U, a morphism landing in U factors through the open subscheme via `liftToOpen` (`range_le_range_ι`, `liftToOpen_comp_ι`). The map `ιTopIso`, which is `U.ι.appLE U ⊤` and is an isomorphism by a Mathlib instance, compares sections over U with the global sections of the open subscheme, and `appLE_eq_ιTopIso_comp` writes `c.appLE U ⊤` through it. The lemmas `appLE_top_top`, `appLE_congr_hom`, `le_preimage_of_comp_ι` and `appLE_comp_ι` are the bookkeeping for `appLE`. Both assertions then follow from `Stacks.RelativeSpec.affineHomEquiv`, the correspondence between morphisms into an affine scheme and ring maps out of its global sections. They are stated separately; no bundled equivalence is given.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/AffineOpenHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
