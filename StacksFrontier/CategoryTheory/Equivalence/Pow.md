# Addition of integer powers of an autoequivalence

Module `StacksFrontier.CategoryTheory.Equivalence.Pow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an autoequivalence `e : C ≌ C`, `powStepUp` and `powStepDown` compare composition with the forward and inverse functors with incrementing and decrementing the exponent. The definitions use the power recursion when the step is on the same side of zero and cancel a forward–inverse pair by the unit or counit otherwise. The two composite step identities are the whiskered inverse unit and counit, respectively.

`powAdd e n m p h` is a natural isomorphism `(e ^ n).functor ⋙ (e ^ m).functor ≅ (e ^ p).functor` for `h : n + m = p`, the target exponent being explicit as in `shiftFunctorAdd'`. It is defined by recursion on the left exponent, one step at a time (`powAddNat` for `n ≥ 0`, `powAddNegNat` for `n ≤ 0`). The lemmas `powAdd_succ` and `powAdd_pred` give the up- and down-recursions for every integer `n`; on the side of zero where a recursion is not the definition, it is derived from the other one by the two cancellation identities `powStepDown_powStepUp` and `powStepUp_powStepDown`. Integer induction with these recursions proves `powAdd_zero_right` and the cocycle identity `powAdd_assoc` for three powers; `powAdd_zero_left` holds by definition. `powSucc` is `powAdd` with right exponent one (`powAdd_one_right`), with `powSucc_zero` and the recursion `powSucc_succ`.

The module docstring also announces naturality lemmas for the addition law; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Equivalence/Pow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 35 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.Equivalence.powAdd_hom_naturality`, `CategoryTheory.Equivalence.powAdd_inv_naturality`, `CategoryTheory.Equivalence.pow_symm_neg`, `CategoryTheory.Equivalence.refl_functor_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
