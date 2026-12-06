# Naturality of the degree-zero base tensor comparison

Module `StacksFrontier.RingTheory.Dualizing.BaseRingAbsoluteTensorNatural`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, a differential graded `R`-algebra `B` and a fixed differential graded `(R, B)`-bimodule `M`, `baseAbsBalanceNatIso` identifies the relative tensor functor `Bimodule.tensorCompFunctor M` with `absoluteTensorLeftFunctor M.rightModule`, the absolute tensor product with the right `B`-module of `M`. The varying argument is a right differential graded module over `R` placed in degree zero. Its components are `baseAbsBalanceIso`; `baseAbsBalanceNatIso_hom_app` and `baseAbsBalanceNatIso_inv_app` name them as `baseAbsForward` and `baseAbsInverse`. `baseAbsForward_naturality` checks the naturality square on pure tensors, where both functors apply the map to the first factor.

The module docstring also lists a variant with a plain right module as second argument; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/BaseRingAbsoluteTensorNatural.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.baseBimoduleAbsBalanceNatIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
