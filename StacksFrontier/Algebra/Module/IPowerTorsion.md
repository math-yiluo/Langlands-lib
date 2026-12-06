# Modules torsion for the powers of an ideal

Module `StacksFrontier.Algebra.Module.IPowerTorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, an ideal `I` and an `R`-module `M`, the file defines when `M` is `I`-power torsion, characterizes it by the support for finitely generated `I`, and studies the vanishing of the `I`-torsion submodule `M[I]` and the quotient of `M` by its `I`-primary component.

## Definitions

- `IsIPowerTorsion R M I` (Tag 05E6): every `m ∈ M` is killed by `Iⁿ` for some `n > 0`.

The predicate is defined over commutative semirings; the results below use commutative rings.

## Results

- `isIPowerTorsion_iff_support_subset` (Tag 0953): for a finitely generated ideal `I`, the module is `I`-power torsion exactly when its support is contained in `V(I)`. The forward inclusion `support_subset_zeroLocus_of_isIPowerTorsion` does not require finite generation.
- `torsionBySet_pow_eq_bot`: if `M[I] = 0` then `M[Iⁿ] = 0` for all `n ≥ 1`.
- `mem_primaryComponent_of_smul_mem` and `torsionBySet_quotient_primaryComponent_eq_bot`: for finitely generated `I`, the quotient of `M` by its `I`-primary component (Mathlib's `Ideal.primaryComponent`) has no nonzero `I`-torsion.
- `torsionBySet_quotient_primaryComponent_eq_bot_and_isIPowerTorsion_of_exact` (Tag 05EB): this last fact, together with: in a short exact sequence `0 → M₁ → M₂ → M₃ → 0`, if `M₁` and `M₃` are `I`-power torsion then so is `M₂`. Here too `I` is finitely generated.

## Proofs

The support criterion reduces to the cyclic submodule `R ∙ m`, whose support is `V(Ann m)`, and uses that a finitely generated ideal contained in the radical of `Ann m` has a power contained in `Ann m`. The extension property passes to the quotient by the `I`-primary component, which has no `Iⁿ`-torsion by the previous results.

The module docstring also announces a predicate for torsion by the powers of an element and the characterization of `M[I] = 0` by injectivity into localizations (Tag 05EA); neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05E6](https://stacks.math.columbia.edu/tag/05E6) | `IsIPowerTorsion` |  |
| [0953](https://stacks.math.columbia.edu/tag/0953) | `isIPowerTorsion_iff_support_subset` |  |
| [05EB](https://stacks.math.columbia.edu/tag/05EB) | `torsionBySet_quotient_primaryComponent_eq_bot_and_isIPowerTorsion_of_exact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/IPowerTorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 10 are kept. The 4 left out are not needed by the results for which the extract is made: `IsElementPowerTorsion`, `isIPowerTorsion_iff_localization_eq_zero`, `torsionBySet_eq_bot_iff_bigPhi_injective`, `torsionBySet_eq_bot_iff_powers_eq_bot_iff_bigLambda_injective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
