# From universal injectivity on sections to flat cokernels

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.SectionsUniversalInjectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `schemeAppLinearMap` presents a sheaf map as a linear map on sections. On compatible affine opens U of X and V of S, the file localizes that map at a point of U and compares the section-ring actions with the local-ring actions. The lemma `isFlatOverAt_iff_flat_sectionsStalk` says that F is flat over S at x exactly when the stalk F_x is flat over Γ(S,V), for an affine open V containing f(x), because the local ring of S at f(x) is a localization of Γ(S,V); `sectionsStalkModule_compHom_eq` shows that the two Γ(S,V)-actions on F_x, through Γ(X,U) and through the local ring, agree.

For a map α between quasi-coherent modules whose section map is universally injective over Γ(S,V), `isFlatOverAt_cokernel_of_universallyInjective_sections` proves relative flatness of its cokernel at the point when the target module is relatively flat there. The stalk map at the point is again universally injective over Γ(S,V) (Tag 05CL), so flatness of the target stalk over Γ(S,V) passes to the stalk of the cokernel (Tag 058P).

The file gives natural comparisons of sections with the module assigned to the pullback to the spectrum of an affine open, and `universallyInjective_moduleSpecΓ_of_sections` turns the hypothesis on sections over an affine open into the hypothesis on the global sections of that pullback; the converse, announced in the module docstring, is not in this file. On affine schemes, `mono_of_universallyInjective_sections_of_isAffine` gives a monomorphism from the global-sections hypothesis, and `isFlatOver_restrict_cokernel_of_universallyInjective_sections_of_isAffine` gives the flat cokernel conclusion over a base open, assuming quasi-coherence of the cokernel and relative flatness of the target there. Finite-type quasi-coherent modules have finite sections on affine opens (`finite_sections_of_isAffineOpen`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/SectionsUniversalInjectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 24 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFlatOverAt_iff_cokernel_of_universallyInjective_sections`, `AlgebraicGeometry.isFlatOver_restrict_cokernel_of_universallyInjective_sections`, `AlgebraicGeometry.shortExact_map_pullback_of_universallyInjective_sections`, `AlgebraicGeometry.universallyInjective_sections_of_moduleSpecΓ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
