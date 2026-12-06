# Descent of first-cohomology vanishing through completion

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.CompletionVanishingDescends`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isZeroFirstStructureSheafCohomology_of_isIso_c`: if `g : Z → Y` has `𝒪_Y → g_*𝒪_Z` an isomorphism, then `H¹(Z, 𝒪_Z) = 0` implies `H¹(Y, 𝒪_Y) = 0`, because the Leray edge map of the underlying abelian sheaves is injective and the abelian and module-valued vanishing conditions agree. `isIso_c_of_isBirational_of_isNormal` supplies that isomorphism for a proper birational morphism of integral schemes with normal target ([Stacks, Tag 0AY8]). `isZeroFirstStructureSheafCohomology_of_isPullback` preserves the vanishing under base change along a flat morphism `S' → S` of affine schemes, for `X → S` quasi-compact and separated.

`completionVanishingDescends`: for a two-dimensional Noetherian normal local domain `A` whose completion `Â` is a normal domain, `CompletionVanishingDescends A` holds. That is, if `X → Spec A` and `Y → Spec Â` are normal modifications, `H¹(X, 𝒪_X) = 0`, and `Z = X ×_{Spec A} Spec Â` maps to `Y` over `Spec Â`, then `H¹(Y, 𝒪_Y) = 0`. The proof applies flat base change to get `H¹(Z, 𝒪_Z) = 0`, shows `Z` integral (the preimage of the dense punctured-spectrum open stays scheme-theoretically dense under flat base change), shows `Z → Y` proper birational, and applies the two results above; no normality of `Z` is needed. On the way, a modification of the spectrum of a two-dimensional Noetherian normal local domain is an isomorphism over the punctured spectrum, and `strictTransformOpenImmersion_of_isModification` deduces the strict-transform hypothesis of [Stacks, Tag 081S] for it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/CompletionVanishingDescends.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
