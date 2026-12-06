# Quasi-coherent cohomology of pseudo-coherent complexes

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.QuasicoherentCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Strictly perfect complexes on a scheme have quasi-coherent cohomology (`isQuasicoherent_homology_of_isStrictlyPerfect`): the terms are finite-free retracts, and quasi-coherent sheaves are closed under kernels and cokernels. For an m-pseudo-coherent derived object, `isQuasicoherent_homology_of_isPseudoCoherentFrom` proves quasi-coherence of the cohomology in every degree strictly above m. On each approximating open, cohomology there agrees with that of a strictly perfect complex. The condition is local on the scheme.

`isQuasicoherentDerived_of_isPseudoCoherent` concludes that an object pseudo-coherent in all degrees belongs to the derived subcategory with quasi-coherent cohomology.

The module docstring also announces the degree-m clause (locally `H^m(E)` receives an epimorphism from a quasi-coherent module) and the whole of Stacks 08E5; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/QuasicoherentCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_local_epi_homology_of_isPseudoCoherentFrom`, `AlgebraicGeometry.isQuasicoherent_homology_of_isPseudoCoherent_scheme`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
