# Descent of a Galois-fixed geometric irreducible component

Module `StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GaloisFixedComponentDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X over a field k and a separable closure of k, `fixed_geometricComponent_iff_exists_geometricallyIrreducible_component` characterizes a component of the base-changed scheme fixed by every Galois automorphism. It is exactly the inverse image of a component of X whose reduced closed subscheme cut out by the vanishing ideal is geometrically irreducible.

The proof descends the invariant closed subset, then uses `mem_irreducibleComponents_of_preimage_eq` to pass the component property down through the continuous surjective generalizing map. The base change of the descended reduced subscheme has the given irreducible underlying closed subset, so the component is geometrically irreducible by the separable-closure criterion. Conversely, an inverse image of a closed subset from X is fixed by the action over X. The equality in the conclusion is of underlying component subsets.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [038J](https://stacks.math.columbia.edu/tag/038J) | `fixed_geometricComponent_iff_exists_geometricallyIrreducible_component` | fixed_component_descent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/GaloisFixedComponentDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
