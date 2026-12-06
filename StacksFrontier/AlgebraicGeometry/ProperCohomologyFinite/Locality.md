# Locality of coherence of higher direct images

Module `StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S quasi-compact and quasi-separated and F quasi-coherent, `isFiniteType_rightDerivedPlus_of_forall_isAffineOpen` deduces finite type of Rⁱf_*F from finite type of the higher direct images along f restricted over each affine open V ⊆ S, with F restricted to f⁻¹(V). The restriction isomorphism (Tag 01E5) identifies the local modules and the affine opens cover S. If S is locally Noetherian and the local higher direct images are coherent, `isCoherent_rightDerivedPlus_of_forall_isAffineOpen` gives coherence of Rⁱf_*F, from this finite-type criterion and quasi-coherence of Rⁱf_*F (Tag 01XJ).

For f proper, S locally Noetherian and F coherent, `isCoherent_rightDerivedPlus_of_affineBase` proves Rⁱf_*F coherent, assuming as a hypothesis that every higher direct image of a coherent module along a proper morphism onto an affine locally Noetherian scheme is coherent: f restricted over an affine open is proper, and F restricts to a coherent module because X is locally Noetherian. `isCoherent_rightDerivedPlus_of_moduleFinite_cohomology` assumes instead that Hⁿ(X₀, G) is a finite Γ(S₀, 𝒪)-module for every proper X₀ → S₀ onto an affine locally Noetherian S₀ and every coherent G. Conversely, coherence of the higher direct images implies that finiteness by taking affine sections. `forall_isCoherent_rightDerivedPlus_iff_forall_moduleFinite_cohomology` packages the two universal statements as equivalent; neither is proved. The comparisons translate between natural-degree derived functors and the integer-indexed version in nonnegative degrees. The module docstring also announces the corresponding statement for the ordinary direct image; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperCohomologyFinite.isCoherent_pushforward_of_moduleFinite_cohomology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
