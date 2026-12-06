# The residue field of a point in an affine open

Module `StacksFrontier.AlgebraicGeometry.AffineAmbientMinimalPrimes.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U be an affine open in a scheme X, η a point of U and p the corresponding prime of Γ(X, U). `IsAffineOpen.residueFieldAlgEquivIdealResidueField` identifies the residue field at η with the residue field of p by a Γ(X, U)-algebra equivalence. The proof identifies the stalk with the localization of Γ(X, U) at p, then takes residues; compatibility of the localization equivalence with scalars makes the residue equivalence linear over Γ(X, U). No minimality of p is assumed.

The module docstring also announces the reindexing of residue-field products by minimal primes and the description of the sections of the normalization over an affine open; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineAmbientMinimalPrimes/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsAffineOpen.genericPointResidueFieldsAlgEquivMinimalPrimeResidueFieldProduct`, `AlgebraicGeometry.IsAffineOpen.piResidueFieldAlgEquivMinimalPrimeResidueFieldProduct`, `AlgebraicGeometry.normalizationSectionsRingEquivIntegralClosureMinimalPrimeResidueFields`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
