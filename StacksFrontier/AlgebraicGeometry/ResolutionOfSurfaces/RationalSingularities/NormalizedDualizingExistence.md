# Derived pushforward and the dualizing trace pairing

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedDualizingExistence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a rational singularity situation `S` with modification f : X → Spec A, the instance `isLeftAdjoint_derivedPushforward` gives the right adjoint f^! of Rf_* on quasi-coherent derived categories ([Stacks, Tag 0A9E]). For a quasi-coherent F with vanishing first cohomology, `isZero_rightDerived_pushforward_of_pos` shows that the higher direct images Rⁿf_*F vanish for n > 0 (above degree one because the fibres of f have dimension at most one, [Stacks, Tag 0E7D]), so `isZero_homology_derivedPushforward_single` gives Rf_*(F[0]) concentrated in degree zero. `derivedPushforwardSingleIso` identifies H⁰(Rf_*(F[0])) with f_*F, naturally and with no vanishing hypothesis. `bijective_moduleSpecΓFunctor_map`: for a quasi-coherent module G on Spec R, morphisms G → Ñ correspond by global sections to R-linear maps Γ(G) → N.

The file defines `baseDualizingComplex` (ω_A in degree zero), `relativeDualizingComplex` (f^!(ω_A[0])) and, for X locally Noetherian, `DualizingNormalization`: a dualizing module ω_X with an isomorphism f^!(ω_A[0]) ≅ ω_X[0] ([Stacks, Remark 0B4R]).

Given a map c from ω_X[0] to that relative complex, the counit `relativeDualizingTrace` supplies `normalizationTrace` on global sections. `normalizationPairing_eq`: the pairing `normalizationPairing` sends a sheaf map F → ω_X to its map on global sections composed with the trace. `bijective_normalizationPairing`: it is bijective when c is an isomorphism and F is quasi-coherent with vanishing first cohomology. This file does not prove existence of the normalization.

The module docstring also announces that a normalized module satisfies the degree-zero normalization condition and that the normalization determines ω_X up to isomorphism; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedDualizingExistence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 21 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalSingularitySituation.DualizingNormalization.moduleIso`, `AlgebraicGeometry.RationalSingularitySituation.DualizingNormalization.normalizedDualizingModule`, `AlgebraicGeometry.RationalSingularitySituation.isEmpty_dualizingNormalization_of_not_isIsomorphic`, `AlgebraicGeometry.RationalSingularitySituation.moduleSpecΓFunctor_map_pushforward_map`, `AlgebraicGeometry.RationalSingularitySituation.normalizationTrace_eq_pairing_id`, `AlgebraicGeometry.RationalSingularitySituation.pushforwardSingle_obj`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
