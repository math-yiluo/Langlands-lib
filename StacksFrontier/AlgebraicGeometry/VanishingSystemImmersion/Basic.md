# Immersion from sections vanishing on a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme over a commutative ring k, let I define a closed subscheme Z, and let L be invertible. Write Vₙ for the kernel of restriction of global sections of Lⁿ to Z. Given a finite basis of Vₙ and generation off Z, `toProjectiveSpaceOfVanishingSections_eq` identifies the morphism X ∖ Z ⟶ P(Vₙ) glued from the basis with the canonical morphism of Tag 0FCY (`toProjectiveSpaceOfModule`) for the basis sections restricted to X ∖ Z.

For k a field, the theorem `isImmersion_toProjectiveSpaceOfVanishingSections` assumes a generating family t of degree a giving an immersion and generation off Z in degrees n₁ and n = a + n₁, and concludes that for every basis of Vₙ the morphism X ∖ Z → P(Vₙ) is an immersion. At each point off Z choose v ∈ Vₙ₁ and tᵢ both nonvanishing there. The products tⱼv belong to Vₙ by `prodVanishing`. Choose a basis of Vₙ whose first member is tᵢv; on its nonvanishing chart the product ratios are the ratios tⱼ/tᵢ. The chart projection thus recovers the known immersion locally, and changing basis acts by an isomorphism of projective space.

If X is proper over k and L is ample, `exists_bound_generatesOffSupport_and_isImmersion` uses the eventual generation bound and a fixed immersive family to obtain both generation and immersion for all sufficiently large n. For every supplied basis indexed by `Fin (N + 1)`, the resulting immersion into the projective space of `Vₙ` is over `Spec k`: its composite to the base is the restriction of f.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FD5](https://stacks.math.columbia.edu/tag/0FD5) | `exists_bound_generatesOffSupport_and_isImmersion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VanishingSystemImmersion/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 35 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionsVanishingOnSubscheme.basisSection_eq_vanishingFamily`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
