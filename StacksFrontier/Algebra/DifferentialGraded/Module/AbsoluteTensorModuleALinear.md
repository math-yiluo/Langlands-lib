# The A-linear bigraded decomposition of a tensor module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModuleALinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative algebra over a commutative ring `R`, `L` a right differential graded module over a differential graded `R`-algebra, and `N` a right differential graded module over `A` placed in degree zero. The algebras and modules use the same universe. The tensor module `L ⊗_R N` is again a right differential graded module over `A` in degree zero, and `absModGradingModule` is the resulting `A`-module structure on its degree-`n` part. The compatibilities with the `R`-action that the tensor products need are `degreeZeroComponent_isScalarTower` and `degreeZeroComponent_smulCommClass`.

## Main definitions and results

- `DifferentialGradedModule.absModSummandModule` puts the `A`-action on the second factor of the summand `L^p ⊗_R N^q`. The lemma `absModSummand_smul_tmul` gives the action `a • (x ⊗ y) = x ⊗ (a • y)`; the component action on the target satisfies the same formula.
- `absModComponentAEquiv` identifies the direct sum of the summands with `p+q=n` with the degree-`n` component of `L ⊗_R N`, `A`-linearly. It is the underlying `R`-linear decomposition `absModComponentEquiv` with scalar compatibility verified by induction over the direct sum and tensors. The formula `absModComponentAEquiv_lof_tmul` sends a pure tensor in a summand to the same pure tensor in the whole module.
- `absModSummandBaseChange` gives the `A`-linear equivalence `(A ⊗_R L^p) ⊗_A N^q ≃ L^p ⊗_R N^q`, by tensor commutation and cancellation of base change. By `absModSummandBaseChange_tmul`, it sends `(a ⊗ x) ⊗ y` to `x ⊗ (a • y)`.
- `absModSummandToGrading` composes that base-change map with inclusion and the graded decomposition. The formulas `absModSummandToGrading_d_one` and `absModSummandToGrading_d_two` compute the two differential terms on pure tensors, using `A`-linearity of the differential on `N`. By `absModSummandToGrading_differential`, their sum with sign `(−1)^p` on the second term is the differential of `L ⊗_R N` applied to the image; `absModSummandToGrading_differential_linear` extends this equality to linear maps out of a whole summand.

## Watch for

It is the algebra `A` that is placed in degree zero, not `N`. The differential identity is on a single bigraded summand; the full comparison of cochain complexes is not assembled here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleALinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 24 are kept. The 6 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.absModSummandBaseChange_baseChange_tmul`, `DifferentialGradedModule.absModSummandBaseChange_lTensor_tmul`, `DifferentialGradedModule.absModSummandBaseChange_tmul_coe`, `DifferentialGradedModule.absModSummandLof_eq_lof`, `DifferentialGradedModule.absModSummand_isScalarTower`, `DifferentialGradedModule.degreeZero_algebraMap_toAlgebra`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
