# Extension by zero of a family of submodules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IntGradedExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a semiring R, an R-module A, and a family `P : ℕ → Submodule R A`, `Stacks.IntGraded.extend` defines a family on `ℤ` with value `P n` at `n ≥ 0` and the zero submodule of A at `n < 0`. `extend_natCast` is the nonnegative clause by definition. `extend_eq_bot_of_neg` follows by splitting an integer into the natural and negative-successor cases, and `eq_zero_of_mem_extend_of_neg` rewrites membership as membership in the zero submodule. No multiplication, direct sum decomposition, or grading axiom on A is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/IntGradedExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
