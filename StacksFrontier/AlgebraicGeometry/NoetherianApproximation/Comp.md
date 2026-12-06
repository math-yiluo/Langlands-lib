# Composing relative finite type approximations

Module `StacksFrontier.AlgebraicGeometry.NoetherianApproximation.Comp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file composes the steps of a relative finite type approximation when the intermediate scheme is realized on an open of the next scheme.

`Scheme.FiniteTypeApproximation.comp` takes an approximation of `S₁` relative to `U₁` over a diagram `D`, and one of `S` relative to `V` over the first ambient diagram. For `U ⊆ V` it requires an isomorphism `U ≅ U₁` compatible with the inclusions via a map `V ⟶ S₁`, as well as compatibility of the maps to the diagrams. A cofinal index map for the second approximation gives an approximation of `S` relative to `U` over `D`.

The ambient diagram comes from the second approximation and the open diagram from reindexing the first. Pullback squares paste, and `initial_dual_functor_of_cofinal` keeps the open cone limiting. That lemma takes a monotone map with cofinal image and a directed, nonempty source preorder.

Reference is Tag 07RN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NoetherianApproximation/Comp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
