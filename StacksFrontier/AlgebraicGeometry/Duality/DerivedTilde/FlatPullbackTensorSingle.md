# Derived tensor and pullback of one-term complexes

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.FlatPullbackTensorSingle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaves of modules on a ringed site, `tensorComplexSingleSingleIso` places the ordinary total tensor complex of complexes concentrated in degrees 0 and n in degree n, by the unique nonzero contributing bidegree. For modules M, L on a scheme X with L flat, `derivedTensorSingleSingleIsoOfFlat` uses the K-flat one-term complex of L to identify M[0] ⊗ᴸ L[n] with (M ⊗ L)[n], in the locally small model of D(𝒪_X).

For f : X ⟶ S whose module pullback preserves finite limits, `derivedPullbackSingleTensorSingleIso` additionally replaces Lf^*(H[0]) by (f^*H)[0] before tensoring against the flat L in degree n. The exact pullback condition and the flatness of L are separate hypotheses. The form on D_QCoh that the module docstring lists is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/FlatPullbackTensorSingle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.quasiCoherentDerivedPullbackTensorSingleIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
