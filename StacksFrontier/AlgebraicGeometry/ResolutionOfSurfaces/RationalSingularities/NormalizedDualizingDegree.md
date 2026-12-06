# A degree bound for the relative dualizing complex

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedDualizingDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a rational singularity situation f : X → Spec A, if a quasi-coherent F has vanishing first cohomology, then morphisms F[0] → f^!(ω_A[0]) identify with A-linear maps H⁰(X, F) → ω_A (`nonempty_homSingle_relativeDualizingComplex_equiv`, for any A-module ω_A). This follows from the derived pushforward adjunction and the degree-zero pushforward comparison.

In particular the morphisms from 𝒪_X[0] identify with ω_A (`nonempty_homSingle_unit_relativeDualizingComplex_equiv`, for X locally Noetherian) by first-cohomology vanishing and the identification H⁰(X, 𝒪_X) = A. For nonzero ω_A, if the relative complex is a single module placed in degree n, `le_zero_of_iso_singleFunctor` gives n ≤ 0: all morphisms from 𝒪_X[0] would vanish at positive n. This is only one of the two bounds needed for degree-zero concentration.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedDualizingDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
