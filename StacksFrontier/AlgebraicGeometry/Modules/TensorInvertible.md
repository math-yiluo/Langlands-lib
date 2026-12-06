# Quasi-coherence of a tensor product

Module `StacksFrontier.AlgebraicGeometry.Modules.TensorInvertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For quasi-coherent 𝒪_X-modules A and B on a scheme X, `AlgebraicGeometry.Scheme.Modules.stacks_isQuasicoherent_tensorObj` gives quasi-coherence of their sheaf tensor product `stacksTensorObj A B`. This is Stacks Tag 01CE; the proof applies `AlgebraicGeometry.tensorSheaf_isQuasicoherent` on the underlying ringed space. Neither factor is assumed invertible. The results on tensoring by an invertible module that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/TensorInvertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.eq_zero_of_tensorRightMap_eq_zero`, `AlgebraicGeometry.Scheme.Modules.isEquivalence_invertibleTensorRightFunctor`, `AlgebraicGeometry.Scheme.Modules.isInvertible_tensorInverse`, `AlgebraicGeometry.Scheme.Modules.tensorInverse`, `AlgebraicGeometry.Scheme.Modules.tensorInverseCancelIso`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj` is `AlgebraicGeometry.Scheme.Modules.stacks_isQuasicoherent_tensorObj` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
