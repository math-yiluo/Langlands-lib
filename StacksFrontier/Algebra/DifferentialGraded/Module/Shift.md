# Shifting a differential graded module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Shift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a right differential graded A-module M and k ∈ ℤ, `DifferentialGradedModule.shift M k` leaves the underlying module and action unchanged, uses old degree n+k in new degree n, and multiplies the differential by the sign (−1)ᵏ (`shift_grading`, `shift_d`). Reindexing the graded direct sum along addition by k gives the decomposition of the shifted module. The sign is a unit whose square is one and is used in the differential and Leibniz checks.

`shiftMap` keeps the underlying linear map of a homomorphism, and compatibility with the grading and differential makes it a homomorphism between shifts. It preserves composition and identities, giving `shiftFunctor` for each fixed integer. The file does not provide the isomorphisms relating shifts by different integers.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JL](https://stacks.math.columbia.edu/tag/09JL) | `shift` | the shifted module |
| [09JL](https://stacks.math.columbia.edu/tag/09JL) | `shiftMap` | the shifted homomorphism |
| [09JL](https://stacks.math.columbia.edu/tag/09JL) | `shiftFunctor` | the shift functor |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Shift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
