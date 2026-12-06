# Comparing the exceptional dualizing sheaf via the normalized complex

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalDualizingSheafNormalized`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a rational surface singularity with base ring `A`, `localRingDimension_eq_two` gives `dim A = 2` in the natural-number spelling `Dualizing.localRingDimension`, and `baseDualizingComplexShiftIso` identifies the base complex (the sheafification of `ω_A` in degree zero) shifted by `dim A` with the sheafification of `ω_A` in degree `−dim A`. `derivedTildeSingleIso` says that the derived sheafification of a module `M` placed in degree `m` is `M̃` placed in degree `m`, and `derivedCategoryHomologyShiftNatIso` gives `Hᵃ(K⟦n⟧) ≅ H^{n+a}(K)`.

Let `ω_A` be a module that is a dualizing complex of `A` in some single degree, `i : E ⟶ X` the exceptional curve of the blowup in the maximal ideal and `g : E ⟶ Spec κ`. `nonempty_homology_twistedInverseImage_relativeDualizingComplex_iso_dualizingSheaf`: for `dim A = m + 1`, the degree-`m` cohomology of `i^!` of the relative dualizing complex built from `ω_A` in degree zero is isomorphic to the dualizing sheaf `Stacks.Duality.dualizingSheafOverField g` of `E` over the residue field. The proof moves the shift `⟦dim A⟧` across the twisted inverse images, which commute with shifts, applies the complex-level comparison for `ω_A` in degree `−dim A`, and reads `H^{-1}` on the curve as `H^m` before the shift. `nonempty_homologyOne_twistedInverseImage_relativeDualizingComplex_iso_dualizingSheaf` is the case `m = 1`. `nonempty_homologyOne_twistedInverseImage_iso_dualizingSheaf_of_dualizingNormalization` uses a supplied normalization of a quasi-coherent `ω_X` against `ω_A` to give the same comparison for `H¹(i^! ω_X)`. Each conclusion is the existence of an isomorphism in one cohomology degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalDualizingSheafNormalized.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
