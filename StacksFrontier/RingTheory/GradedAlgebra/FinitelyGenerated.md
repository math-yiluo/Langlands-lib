# Algebra generators and the irrelevant ideal

Module `StacksFrontier.RingTheory.GradedAlgebra.FinitelyGenerated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A = ⨁_{n ≥ 0} A_n` be a graded commutative ring. The construction `gradePieceSubmodule` views each `A_n` as an `A₀`-submodule. For a family `f_i` of homogeneous elements of strictly positive degrees, `generates_algebra_iff_generates_irrelevant` identifies generation of A as an `A₀`-algebra with generation of `A₊ = ⨁_{n > 0} A_n` as an ideal.

In one direction a polynomial in the `f_i` is congruent to a degree-zero scalar modulo their ideal; if the polynomial lies in `A₊`, the scalar must vanish. In the other direction, project an ideal expression for a degree-n element to degree n: the coefficient of each `f_i` is replaced by its degree-`(n − deg f_i)` part, or the term vanishes when `deg f_i > n`. Strong induction then gives algebra generation. The family need not be finite.

The module docstring announces that the graded pieces of a finitely generated graded module are finite over `S₀`; that result and the finiteness results leading to it are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07Z4](https://stacks.math.columbia.edu/tag/07Z4) | `generates_algebra_iff_generates_irrelevant` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.1.1 | `gradePieceSubmodule` |  |
| EGA | II 2.4.5 | `gradePieceSubmodule` | case A = S_0 |
| EGA | II 2.1.1 | `mem_irrelevant_of_mem_of_pos` | S_n ⊆ S_+ for n > 0 |
| EGA | II 2.1.3 | `mem_adjoin_of_span_eq_irrelevant` | necessity |
| EGA | II 2.1.3 | `generates_algebra_iff_generates_irrelevant` |  |
| EGA | II 2.1.4 | `generates_algebra_iff_generates_irrelevant` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GradedAlgebra/FinitelyGenerated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 12 are kept. The 8 left out are not needed by the results for which the extract is made: `decompose_smul_mem`, `exists_finset_homogeneous_span_eq_top`, `fg_gradePieceSubmodule`, `finite_proj_image_closure`, `graded_module_pieces_finite`, `instTowerZero`, `mem_gradePieceSubmodule`, `module_finite_of_span_homogeneous`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
