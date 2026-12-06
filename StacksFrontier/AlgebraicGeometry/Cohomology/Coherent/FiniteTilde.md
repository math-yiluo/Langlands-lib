# Finite associated modules on affine opens

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.FiniteTilde`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isFiniteType_restrict` shows that restriction along an open immersion preserves finite type: restriction is isomorphic to pullback, which preserves finite type. Consequently `isFiniteTildeOn_of_isQuasicoherent_of_isFiniteType` shows that a quasi-coherent module sheaf of finite type is associated to a finite module over the ring of sections on each affine open `U`, that is, satisfies the library's predicate `IsFiniteTildeOn F U hU`.

On an affine chart the restricted quasi-coherent sheaf is associated to its module of global sections. The sheaf remains of finite type, and the affine criterion for an associated sheaf gives finiteness of this module. This is implication (2) to (4) in [Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ), without a Noetherian hypothesis for this direction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/FiniteTilde.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteTildeOn_of_isCoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
