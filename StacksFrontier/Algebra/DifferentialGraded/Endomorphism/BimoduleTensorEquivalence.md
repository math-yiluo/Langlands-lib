# Full faithfulness of the tensor-module functor for differential graded bimodules

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleTensorEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A,B` be differential graded algebras over a commutative ring `R`, with algebras and modules in the common universe of `R`. The functor `DifferentialGraded.Bimodule.tensorFunctor`, given on maps by `tensorMap`, sends differential graded `(A,B)`-bimodules to right differential graded modules over the graded tensor product `Aᵒᵖ ⊗ B`. The theorem `tensorActionApply_tmul` computes the combined action `tensorActionApply` on homogeneous elements as `x · (a ⊗ b) = (−1)^(|a||x|) a x b`, with `a` read in `A` through the graded-opposite comparison.

The formulas `tensorActionApply_includeLeft` and `tensorActionApply_includeRight` recover the two factor actions, with the sign for the left one. Thus a map linear for the tensor action respects the bimodule actions: `tensorGradedPreimage` does this for graded maps, and `tensorMapPreimage` adds compatibility with the differential. This proves `tensorFunctorFullyFaithful`.

For a right module `N` over the graded tensor product, `toTensorModuleOfTensorModuleIso` identifies the tensor module reconstructed from the associated bimodule with `N`, by the identity on the underlying complex. The action equality (`tensorActionApply_ofTensorModule`) is proved on homogeneous pure tensors by cancellation of two equal signs and extends by `DifferentialGradedAlgebra.tensorProduct_induction`. This gives an objectwise witness of essential surjectivity; the equivalence package announced in the module docstring is not defined here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleTensorEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 22 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
