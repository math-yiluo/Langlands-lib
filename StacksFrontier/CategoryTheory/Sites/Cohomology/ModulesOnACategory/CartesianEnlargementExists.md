# A common cardinal bound for cartesian detection and factorization

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianEnlargementExists`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf with commutative section rings and supplied derived base change, `exists_cardinal_small_nonzero_map_and_factorization` gives a single cardinal κ with two properties. Every nonzero cartesian derived object receives a nonzero map from a cartesian object of size at most κ. Every map from such a bounded cartesian object into a countable coproduct of cartesian objects in the ambient derived category factors through a sum of cartesian objects of size at most κ mapped into their corresponding summands.

`exists_hasCartesianEnlargement` (commutative section rings) gives `κ₀` such that `HasCartesianEnlargement` holds at every `κ ≥ max ℵ₀ κ₀`: a subcomplex with at most `κ` sections of a complex representing a cartesian object lies in a subcomplex with at most `κ` sections that again represents a cartesian object. It runs countably many iterations that absorb the section requirements for all morphisms of `C` at once. `exists_small_cartesian_factorization` gives `κ₀` such that, for `κ ≥ κ₀` at which `HasCartesianEnlargement` holds, every morphism `A ⟶ B` of `D(O)` with `B` cartesian and `|A| ≤ κ` factors through a cartesian object of size at most `κ`: one shrinks a source model, takes the image subcomplex, then enlarges it. The main theorem takes `κ` above all these thresholds and the factorization bound for `D(O)`, and applies the factorization summand by summand.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYZ](https://stacks.math.columbia.edu/tag/0GYZ) | `exists_cardinal_small_nonzero_map_and_factorization` | both conclusions, at one cardinal, for a presheaf of commutative rings |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargementExists.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
