# A finite-type module in degree zero is zero-pseudo-coherent

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.FiniteTypeDegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type module F on a ringed space, `exists_epi_finiteFree_of_isFiniteType` supplies around each point an epimorphism from a finite free module onto the restriction of F to an open subspace. `exists_epi_finiteFree_of_epi_free_over` transports a finite-family generating epimorphism on the restricted site to the open ringed subspace by the site equivalence and reindexing the generators. `SheafOfModules.IsFiniteType.of_iso` transports finite type along an isomorphism of sheaves of modules.

`isPseudoCoherentFrom_singleFunctor_zero_of_isFiniteType` proves 0-pseudo-coherence of F[0] from these epimorphisms: a finite free module in degree zero is strictly perfect and provides an isomorphism on higher cohomology (both sides zero) and an epimorphism in degree zero. A finite-type hypothesis alone is not used to claim pseudo-coherence at smaller cutoffs.

The module docstring announces both directions of Tag 09V9(1) and their equivalence; only the direction from finite type to 0-pseudo-coherence is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/FiniteTypeDegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isFiniteType_of_isPseudoCoherentFrom_singleFunctor_zero`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_singleFunctor_zero_iff_isFiniteType`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
