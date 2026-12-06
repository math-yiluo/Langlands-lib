# Primes and points of an affine open

Module `StacksFrontier.AlgebraicGeometry.Divisors.Norm.NonvanishingLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine open U of a scheme X and a prime q of Γ(X,U), `AlgebraicGeometry.IsAffineOpen.primeIdealOf_fromSpec` identifies the prime attached to the point hU.fromSpec(q) in U with q. The statement takes membership of that point in U as an explicit hypothesis. The proof applies injectivity of the open embedding `hU.fromSpec` to Mathlib's identity expressing that it recovers a point from its attached prime. The description of the nonvanishing locus of a norm along a finite projective morphism, its hypotheses for a finite locally free morphism and the rest of the dictionary between points and primes, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/Norm/NonvanishingLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsAffineOpen.fromSpec_mem`, `AlgebraicGeometry.IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf`, `AlgebraicGeometry.comap_primeIdealOf_app`, `AlgebraicGeometry.finite_projective_app_of_isFiniteLocallyFree`, `AlgebraicGeometry.mem_basicOpen_iff_forall_of_comap`, `AlgebraicGeometry.mem_basicOpen_projectiveNorm_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
