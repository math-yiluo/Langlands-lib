# Nonnegative truncation of a graded sheaf algebra

Module `StacksFrontier.AlgebraicGeometry.RelativeProjGradedIdeal.NonnegTruncation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `ℤ`-graded sheaf algebra A on S, `nonnegTruncation` retains `A_n` in degrees `n ≥ 0` and replaces negative pieces by zero. Multiplication is unchanged when both inputs have nonnegative degree and is zero otherwise; the unit is unchanged. The associativity and unit laws reduce to those of A in nonnegative degrees and to zero when a negative piece occurs. The truncation vanishes in negative degrees with no hypothesis on A (`vanishesInNegativeDegrees_nonnegTruncation`), is commutative when A is (`isCommutative_nonnegTruncation`), and has quasi-coherent pieces when A has (`isQuasicoherent_piece`); a zero piece is quasi-coherent as the kernel of the identity of the quasi-coherent `A_0`.

If A is commutative with quasi-coherent pieces, `nonnegSheafGradedAlgebra` bundles the truncation as a graded algebra for relative Proj. For `p : X → S` and a commutative graded sheaf algebra B on X, `pushforwardNonnegSheafGradedAlgebra` applies the construction to `p_* B`, assuming each `p_* B_n` is quasi-coherent. The latter property is a hypothesis, not a pushforward theorem here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.6.1 | `pushforwardNonnegSheafGradedAlgebra` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/NonnegTruncation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 27 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.NonnegTruncation.nonnegSheafGradedAlgebra_piece`, `Stacks.AlgebraicGeometry.NonnegTruncation.piece_of_nonneg`, `Stacks.AlgebraicGeometry.NonnegTruncation.pushforwardNonnegSheafGradedAlgebra_piece_ofNat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
