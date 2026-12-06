# Mayer–Vietoris and perfect proper derived direct images

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.MayerVietorisTorDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a perfect proper morphism f : X → S with S Noetherian and a perfect complex E on X, `isPerfect_derivedPushforward_of_isPerfect` proves that Rf_*E is perfect on S (Tag 0B6G). There is no extra hypothesis about the Tor dimension of the output: `hasFiniteTorDimension_derivedPushforward_affineOpen` proves the required bound for the direct image over each affine open of S. Those bounds yield locally finite Tor dimension, which combines with pseudo-coherence.

The key intermediate theorem `hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine_target` works over an affine target with quasi-compact, quasi-separated source and perfect morphism. Its input complex has quasi-coherent cohomology and finite Tor dimension. An induction over affine opens reduces to the case when the source is affine. On two opens, the derived Mayer–Vietoris triangle gives the bound for their union using the bounds on both opens and their intersection.

The abstract induction theorem `hasFiniteTorDimension_schemeDerivedPushforward_of_affine_induction`, for a quasi-compact quasi-separated source, assumes a restriction-stable input condition and a bound in the affine-source case. The file provides the comparison of the restricted pushforward with restriction followed by pushforward (`restrictedDerivedPushforwardIso`, `restrictedDerivedPushforwardRestrictFunctorIso`) and the cover/intersection identities (`range_hom_opensι` and its `_union`, `_inter` forms). `hasFiniteTorDimension_restrictFunctor` proves that finite Tor dimension is preserved by restriction to open subschemes. In the proper case, X is Noetherian, the preimages of affine opens are quasi-compact and quasi-separated, the cohomology sheaves of E are coherent, hence quasi-coherent, and E has finite Tor dimension on the quasi-compact X, which passes to the restrictions.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B6G](https://stacks.math.columbia.edu/tag/0B6G) | `isPerfect_derivedPushforward_of_isPerfect` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 III 6.3 | `hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine_target` | special case |
| SGA | 6 0 3.1 | `isPerfect_derivedPushforward_of_isPerfect` | special case |
| SGA | 6 0 4.1 | `isPerfect_derivedPushforward_of_isPerfect` |  |
| SGA | 6 III 4.8.1 | `isPerfect_derivedPushforward_of_isPerfect` | special case |
| SGA | 6 IV 2.12 | `isPerfect_derivedPushforward_of_isPerfect` | special case |
| SGA | 6 IV 3.3.2 | `isPerfect_derivedPushforward_of_isPerfect` | 3.3.2.3, special case |
| SGA | 6 XIV 2.2 | `isPerfect_derivedPushforward_of_isPerfect` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/MayerVietorisTorDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
