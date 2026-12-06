# Composition of differential graded bimodules and a conditional derived comparison

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleComposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For differential graded algebras `A,B,C` over a commutative ring `R`, a differential graded `(A,B)`-bimodule `N` and a differential graded `(B,C)`-bimodule `N'`, `DifferentialGraded.Bimodule.compTensor` is the `(A,C)`-bimodule `N ⊗_B N'`. Left multiplication by a homogeneous element of `A` is a homogeneous right-linear map of `N` (`leftMulHomogeneous`). The cochain conversion `DifferentialGradedModule.homogeneousMapCochain` converts it to an endomorphism cochain and totalization recovers the map. Applying the differential graded tensor functor gives `compLeftAction`; the formula `compTensor_leftActionTotal_tensorPure` acts on pure tensors by `a(x ⊗ y)=(ax)⊗y`.

The maps `propertyPResolutionHom` are quasi-isomorphisms from the chosen property-(P) replacements. The bimodule `compTensorResolution` is the ordinary tensor product of those replacements. The equivalence `isIso_derivedTensorBaseChangeComparison_iff` rewrites invertibility of the canonical base-change map as invertibility of the derived-to-ordinary tensor counit on the base-change module.

The construction `derivedTensorFunctorCompIso` identifies the composite of the derived tensor functors of `N,N'` with the derived tensor functor of `compTensorResolution`. Besides invertibility of the base-change map it takes three kinds of input: `QuasiIsoInvertsDerivedTensor` for both pairs, the comparison for plain composite bimodules under its counit hypothesis (`DerivedTensorCompositionData`), and transfer of that counit hypothesis to the property-(P) replacements (`BaseChangeDevissage`). The isomorphism composes the changes of bimodule along the two resolutions with the supplied comparison. These three inputs are hypotheses, not proved in this file. The bimodule statements take A, B, C with carriers in the universe of R.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZ3](https://stacks.math.columbia.edu/tag/0BZ3) | `compTensor` | the composite bimodule N'' = N (x)_B N' as an (A, C)-bimodule |
| [0BZ5](https://stacks.math.columbia.edu/tag/0BZ5) | `compTensorResolution` | the bimodule N'' described in the proof |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleComposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 34 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.compTensor_rightModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
