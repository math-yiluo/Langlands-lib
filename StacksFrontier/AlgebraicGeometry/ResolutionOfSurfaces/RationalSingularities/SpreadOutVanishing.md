# Spreading out first structure-sheaf cohomology vanishing

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.SpreadOutVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a normal modification of the spectrum of a two-dimensional Noetherian local normal domain. At a closed point x, suppose a proper morphism g : X′ → X is an isomorphism away from x and H¹(X′, 𝒪) vanishes. Then the pullback of X′ to Spec 𝒪_{X,x} has vanishing first structure-sheaf cohomology (`isZeroFirstStructureSheafCohomology_of_isPullback_fromSpecStalk`).

The proof takes an affine open neighbourhood V of x and the punctured open U = X ∖ {x}, over which g is an isomorphism. `subsingleton_cohomologyPresheaf_one_preimage_of_isIso_morphismRestrict` is the Mayer–Vietoris step, for any morphism that is an isomorphism over an open U with V ∪ U = X: if H¹(X′, 𝒪), H¹(V, 𝒪) and H²(X, 𝒪) vanish, so does H¹(g⁻¹V, 𝒪). The H² vanishing comes from the dimension bound for fibres of a modification (`subsingleton_cohomologyPresheaf_two_top_of_isModification`, [Stacks, Tag 02V7]). Flat base change along Spec 𝒪_{X,x} → V then gives the stated vanishing. The theorem assumes global vanishing on the spread-out scheme, rather than proving it from the local pullback.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/SpreadOutVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
