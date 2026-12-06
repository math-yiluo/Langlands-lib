# Submodules of localized modules

Module `StacksCore.Algebra.Module.LocalizedModule.Submodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative semiring, `p` a submonoid of `R`, and `S` the commutative semiring obtained by localizing `R` at `p`. Let `f : M →ₗ[R] N` exhibit the localization of the `R`-module `M`, with `N` an `S`-module and compatible scalar actions.

For an `R`-submodule `M'` of `M`, `Submodule.localized₀_eq_top_iff` says that its localized submodule is all of `N` exactly when each `m ∈ M` has some multiple `t • m ∈ M'` with `t ∈ p`. The forward proof clears a denominator and then multiplies by another element of `p` to obtain equality in `M`; the converse represents every element of `N` as a fraction. Restriction of scalars gives the `S`-linear version `Submodule.localized'_eq_top_iff`. Applying it to the `R`-span of a set `T` gives `Submodule.span_image_eq_top_iff`, the criterion for `f(T)` to span `N` over `S`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02C8](https://stacks.math.columbia.edu/tag/02C8) | `localizedQuotientEquiv` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Algebra/Module/LocalizedModule/Submodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Submodule.image_toLocalizedQuotient'`, `Submodule.localized'_comap_restrictScalars`, `Submodule.localized'_eq_top_of_le`, `Submodule.localized'_surjective`, `Submodule.span_image_eq_top_of_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
