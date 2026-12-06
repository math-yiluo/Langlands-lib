# Relative pseudo-coherence under principal localization

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rf be a localization of R away from f and A a finite-type Rf-algebra, with compatible scalar towers and all rings and modules in one universe. For a localization Ag of A away from g, `localization_preserves_relativePseudoCoherent` states that if K in D(A) is relatively m-pseudo-coherent over Rf, then its derived extension of scalars to Ag is relatively m-pseudo-coherent over R; the same implication holds for relative pseudo-coherence in all degrees. Only this direction is proved.

The proof presents Rf as R[x]/(fx − 1), where fx − 1 is regular (`isRegular_C_mul_X_sub_one`), so `isModulePseudoCoherent_of_ker_eq_span` gives a two-term finite free resolution and presentations over Rf can be replaced by presentations over R. For the target, g is lifted to a polynomial presentation, and flat base change identifies localizing after restriction of scalars with restricting the localization.

`isModuleRelativelyPseudoCoherent_localizationAway` shows that if a finite-type R-algebra A is relatively pseudo-coherent over R as a module over itself, so is any localization of A away from one element; the proof uses the presentation A[x] → A[1/a] and the composition theorem. `isModuleRelativelyPseudoCoherentFrom_of_algEquiv` and `isModuleRelativelyPseudoCoherent_of_algEquiv` transport this self-module property along an R-algebra isomorphism, in one degree m or in all degrees. The file also contains the helpers `isModulePseudoCoherent_of_shortExact`, `isPseudoCoherentFrom_restrictScalars_ringEquiv`, `mapDerivedCategoryCompIso` and `mapDerivedCategoryIso`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0679](https://stacks.math.columbia.edu/tag/0679) | `localization_preserves_relativePseudoCoherent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
