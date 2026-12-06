# First cohomology or splitting of an exact sequence

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isZero_cohomologyOverField_of_topologicalKrullDim_le` gives vanishing of `Hⁱ(X, F)` for every module `F` and every `i` above the dimension of a scheme proper over a field, via Grothendieck vanishing for the underlying abelian sheaf on a Noetherian space. In the Cohen–Macaulay curve situation, `SecondCohomologyVanishing` is the statement that `H²(X, −)` vanishes, and `secondCohomologyVanishing` proves it. `bijective_of_surjective_of_finrank_eq_one` is linear algebra: a surjection from a one-dimensional space onto a nonzero space is bijective.

For a sheaf `ω`, the structure `FirstCohomologyDuality` holds a natural additive equivalence between maps from a quasi-coherent sheaf to `ω` and `k`-linear functionals on its first cohomology. For a short exact sequence `0 → F₁ → F₂ → F₃ → 0`, the long exact sequence gives `surjective_cohomologyOverFieldMap_f_of_isZero` (`Hⁿ(F₁) → Hⁿ(F₂)` is onto when `Hⁿ(F₃) = 0`), `surjective_cohomologyOverFieldMap_g_of_isZero` (`Hⁿ(F₂) → Hⁿ(F₃)` is onto when `Hⁿ⁺¹(F₁) = 0`) and `finrank_zeroth_le_finrank_first` (`dim H⁰(F₃) ≤ dim H¹(F₁)` when `H⁰(F₂) → H⁰(F₃)` is zero).

Assume the duality, second-cohomology vanishing, and `dim H¹(X, ω) = 1`. In an exact sequence `ω → F → Q → 0` with `H¹(X, Q) = 0`, `surjective_cohomologyOverFieldMap_one_of_exact` shows that `H¹(X, ω) → H¹(X, F)` is onto, and `bijective_cohomologyOverFieldMap_one_of_exact` that it is bijective if the target is nonzero. With `ω` and `F` quasi-coherent, `exists_retraction_of_bijective` uses the duality to turn the inverse into a retraction of `ω → F`. Hence `isZero_firstCohomology_or_iso_biprod`: either `H¹(X, F) = 0`, or `F ≅ ω ⊞ Q` compatibly with both maps.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02UZ](https://stacks.math.columbia.edu/tag/02UZ) | `isZero_cohomologyOverField_of_topologicalKrullDim_le` | the vanishing Hⁱ(X, ℱ) = 0 for i above the dimension, for the modules on a scheme proper over a field, read through the comparison of Tag 01F1 (1) with the cohomology of the underlying abelian sheaf |
| [02UZ](https://stacks.math.columbia.edu/tag/02UZ) | `secondCohomologyVanishing` | degree two on a one-dimensional proper scheme over a field, which is what Situation 0B5D consumes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
