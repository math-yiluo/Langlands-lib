# The regular tensor module read as a base-change bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeRegularBimodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For differential graded algebras `B,C` over a commutative ring `R` in the common universe, `DifferentialGraded.Bimodule.baseChangeRegularBimoduleIso` identifies the regular right module of `Bᵒᵖ ⊗_R C`, read as a differential graded `(B,C)`-bimodule, with `{}_B(B ⊗_R C)_C`. The underlying right module comparison is upgraded by proving compatibility with the left actions (`oppTensorEquiv_leftActionTotal`).

The map `oppGradingElem` reads a homogeneous element of `B` in its graded opposite. For homogeneous `b` of degree `n` and an element of total degree `q`, `oppTensorEquiv_mul_oppIncludeLeft` turns right multiplication by the opposite image of `b` into left multiplication by `b ⊗ 1`, with sign `(−1)^(nq)`. This is computed on homogeneous pure tensors and extended to homogeneous sums. The sign cancels the same sign in the left action attached to the regular module; on the base-change bimodule `baseChangeBimodule_leftActionTotal` identifies the action directly with multiplication by `b ⊗ 1`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeRegularBimodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
