# Making irreducible components geometrically irreducible by a finite extension

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometric.ComponentsOverFiniteSeparableExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.exists_finite_separable_extension_geometricallyIrreducible_components` (Tag 054R): for a scheme X with f : X → Spec k locally of finite type and finitely many irreducible components, there is a finite separable extension k′/k such that every irreducible component of X_{k′}, with its reduced induced closed subscheme structure, is geometrically irreducible over k′.

Let K be a separable closure of k. `finite_irreducibleComponents_baseChange_of_isSepClosure` shows that X_K still has finitely many irreducible components: each maps into an irreducible component of X, with finitely many over each. Each component of X_K is the preimage of a component over a finite subextension, and E is the compositum of these finitely many fields, finite and separable over k. `geometricallyIrreducible_irreducibleComponents_of_forall_le` shows that over such an E every irreducible component is geometrically irreducible, using `preimage_eq_of_le_of_preimage_eq` to identify the preimage in X_K of a component of X_E with a component of X_K, and the fact that a scheme over E irreducible after base change to K is geometrically irreducible.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054R](https://stacks.math.columbia.edu/tag/054R) | `exists_finite_separable_extension_geometricallyIrreducible_components` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometric/ComponentsOverFiniteSeparableExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
