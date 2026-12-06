# Quasi-compactness of relative Proj over the base

Module `StacksFrontier.AlgebraicGeometry.RelativeProjFiniteType.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of nonnegatively graded algebras A on a scheme S, `IsFiniteType` requires each point to have an affine neighbourhood U where the structure map `Γ(U, 𝒪_S) → A(U)` is of finite type. Under this condition `quasiCompact_toBase` proves that `Proj_S(A) → S` is quasi-compact.

On such an open the base restriction is the projective-spectrum chart, whose morphism factors through `Spec A(U)₀`. The scalar tower gives finite type of `A(U)` over `A(U)₀`, and the surjective degree-zero projection gives finite type of `A(U)₀` over `Γ(U, 𝒪_S)`. The chart is quasi-compact and locally of finite type over U; the witnessing opens cover S. The module docstring announces that the structure morphism is also locally of finite type; that global statement is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07ZY](https://stacks.math.columbia.edu/tag/07ZY) | `quasiCompact_toBase` | relative_proj_finite_type |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.7.1 | `quasiCompact_toBase` | (ii) |
| EGA | II 4.6.18 | `quasiCompact_toBase` | f quasi-compact |
| EGA | II 3.4.1 | `quasiCompact_toBase` | quasi-compactness |
| EGA | II 3.1.3 | `quasiCompact_toBase` | quasi-compact |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjFiniteType/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjFiniteType.locallyOfFiniteType_toBase`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
