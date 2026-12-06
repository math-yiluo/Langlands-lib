# Tensoring with a differential graded bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A,B` be differential graded algebras over a commutative ring `R`, let `M` be a right differential graded `A`-module, and let `N` be a differential graded `(A,B)`-bimodule, all in the common universe. The relative tensor product `M ⊗_A N` is a right differential graded `B`-module.

## Main definitions and results

- `DifferentialGraded.Bimodule.BalancedBilinearMap` is an `R`-bilinear map on `M × N` that adds degrees, satisfies the signed chain rule, is balanced over `A` on homogeneous elements and is right `B`-linear in the second variable.
- `TensorDGFunctorData` bundles the differential graded functor with the universal balanced pure-tensor map into each object. Any balanced bilinear map to a differential graded `B`-module factors uniquely through it by a differential graded module morphism. The field `map_pure` gives the action on homogeneous maps: `f` acts by `x ⊗ y ↦ f(x) ⊗ y`.
- `tensorDGFunctor` constructs such data; `tensorCompFunctor` and `tensorHomotopyFunctor` are the induced functors on module and homotopy categories. The natural isomorphism `tensorCompFunctor_quotient` compares tensoring before and after passing to homotopy classes.

## Proof

For degree `k`, take the quotient of `⨁_{p+q=k} M^p ⊗_R N^q` by the homogeneous balancing relations `(x a) ⊗ y − x ⊗ (a y)`. The signed tensor differential `d(x ⊗ y)=d(x) ⊗ y + (−1)^p x ⊗ d(y)` descends because the balancing relations are stable under it. The direct sum of the quotients is compared with the ungraded balanced quotient; the latter gives the universal lift. The right action is induced by the action on `N`, and verification of the Leibniz rule, functoriality and the differential on maps reduces to homogeneous pure tensors.

The quotient construction is internal to the proof. The public tensor functor is specified by the balanced universal property and the pure-tensor map formula.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LM](https://stacks.math.columbia.edu/tag/09LM) | `tensorDGFunctor` | the DG functor |
| [09LM](https://stacks.math.columbia.edu/tag/09LM) | `tensorCompFunctor` | the ordinary functor |
| [09LQ](https://stacks.math.columbia.edu/tag/09LQ) | `tensorCompFunctor` | the functor Mod_(A,d) -> Mod_(B,d), M \|-> M (x)_A N |
| [09LM](https://stacks.math.columbia.edu/tag/09LM) | `tensorHomotopyFunctor` | the homotopy functor |
| [09LM](https://stacks.math.columbia.edu/tag/09LM) | `tensorCompFunctor_quotient` | compatibility with the quotient |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
