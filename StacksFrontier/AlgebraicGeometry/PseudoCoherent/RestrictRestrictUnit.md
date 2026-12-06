# The structure module under the nested-open comparison

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictRestrictUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For corresponding opens W ⊆ U of X and V of X|U, the comparison functor `compare` from modules on (X|U)|V to modules on X|W takes the structure module to the structure module (`unitIso`). Its comparison of structure sheaves of rings is an isomorphism on each open (`isIso_structureSheafCompare_app`), being induced by an inclusion between two equal opens of X (`isIso_presheaf_map_of_eq`). For an isomorphism of rings f : A ⟶ B, `ModuleCat.restrictScalarsSelfIso` identifies A with B with scalars restricted along f; these isomorphisms give `unitIsoVal` and hence `unitIso`.

Since `compare` is additive, `isDirectSummandOfFiniteFree_compare` shows that it takes a retract of a finite direct sum of structure modules to such a retract. It also preserves zero objects, so `isStrictlyPerfect_compare` transports strictly perfect complexes: boundedness and the finite-free summand condition survive termwise.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictRestrictUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
