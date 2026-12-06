# Tensor–Hom currying for cochain complexes

Module `StacksFrontier.Homology.HomComplex.Currying`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integer-indexed complexes of `R`-modules over a commutative ring `R`, with modules in the universe of `R`, `curryIso` identifies `Hom•(K, Hom•(L, M))` with `Hom•(K ⊗_R L, M)` (Hom complexes `HomComplexR`, total tensor complex `K ⊗ L`). The degree-`n` map takes `α` to the cochain given on each tensor summand by `x ⊗ y ↦ (α(x))(y)`, where `x`, `y` have degrees `r`, `s` and the result has degree `r + s + n` (`curryIso_hom_apply`). Evaluation on pure tensors and descent from the summands give inverse linear maps (`cochainCurryEquiv`); the signed tensor differential yields `curryCochain_comm`. `curryIso_naturality_left`, `curryIso_naturality_middle` and `curryIso_naturality_right` give contravariance in `K`, `L` and covariance in `M`.

Passing to degree-zero cocycles yields `tensorHomEquiv`, a bijection between morphisms of complexes `K ⟶ Hom•(L, M)` and `K ⊗ L ⟶ M`, natural in `K` and `M` (`tensorHomEquiv_naturality_left`, `tensorHomEquiv_naturality_right`); `homComplexFunctor` is `Hom•(L, -)` acting by postcomposition. The module docstring also announces the closed and symmetric monoidal structure on cochain complexes built from this adjunction; it is not in the file.

Reference: Stacks Tag [0A5Y](https://stacks.math.columbia.edu/tag/0A5Y).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A5Y](https://stacks.math.columbia.edu/tag/0A5Y) | `curryIso` |  |
| [0A5Y](https://stacks.math.columbia.edu/tag/0A5Y) | `curryIso_hom_apply` |  |
| [0A5Y](https://stacks.math.columbia.edu/tag/0A5Y) | `curryIso_naturality_left` |  |
| [0A5Y](https://stacks.math.columbia.edu/tag/0A5Y) | `curryIso_naturality_middle` |  |
| [0A5Y](https://stacks.math.columbia.edu/tag/0A5Y) | `curryIso_naturality_right` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Currying.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 36 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
