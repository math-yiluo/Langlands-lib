# Embedding DG modules in dual cell modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DualCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a right DG module M over a DG algebra A over a commutative ring, `DifferentialGradedModule.exists_dual_injection` constructs an injective DG map φ : M → I, where I is the graded character dual of a direct sum `twoCellSum` of left cells (two-cells and split pairs of shifts of A). It reflects boundaries: if φ(x) = d_I w, then x = d_M y, for every x, not only cocycles. The theorem also supplies an admissible short exact sequence 0 → ∏ᵢ A^∨[kᵢ] → I → ∏ᵢ A^∨[kᵢ + 1] → 0. Here A^∨ is the graded ℚ/ℤ-character dual.

The map is double-dual evaluation followed by the dual of a surjective left cell cover of M^∨. For a homogeneous non-boundary x, a character of Mⁿ vanishing on boundaries and not on x extends by zero to a cocycle of M^∨ (`exists_separating_cocycle`). The cover lifts it to a cocycle, on which a boundary in I evaluates to zero, contradicting separation (`exists_eq_d_of_mem_grading`); decomposition by degree handles arbitrary elements. The exact sequence comes from dualizing the cell sequence, reversing the arrows: `DifferentialGraded.LeftModule.isAdmissibleShortExact_dualMap` shows that the graded dual of an admissible short exact sequence of left modules is one of right modules, given exactness of the dual sequence in the middle as a hypothesis; the duals `dualGradedMap` of the two graded splittings witness admissibility.

R, A, M and the index type all live in one universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KT](https://stacks.math.columbia.edu/tag/09KT) | `exists_dual_injection` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DualCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
