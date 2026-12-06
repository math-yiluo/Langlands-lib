# Induced algebra structures on subsemirings

Module `StacksCore.Algebra.Algebra.Subalgebra.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative semiring `R`, an `R`-algebra `S`, and subsemirings `R' ⊆ R` and `S' ⊆ S`, `Algebra.ofMapLE` gives `S'` the structure of an `R'`-algebra when the image of `R'` under `algebraMap R S` lies in `S'`. The construction regards `S'` as an `R'`-subalgebra of `S`, using the image inclusion for the algebra-map membership condition.

The definition is reducible, not an instance, and the file gives no `simp` lemmas for the induced algebra map or scalar action; its docstring leaves them to the user.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [074A](https://stacks.math.columbia.edu/tag/074A) | `Subalgebra.algebra` |  |
| [074A](https://stacks.math.columbia.edu/tag/074A) | `Subalgebra.isScalarTower_mid` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Algebra/Algebra/Subalgebra/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `IsScalarTower.ofMapLE`, `Subalgebra.centerCongr`, `Subalgebra.centerCongr_apply_coe`, `Subalgebra.centerCongr_symm_apply_coe`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
