# Vanishing of the middle higher direct images of projective twists

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For projective n-space over any scheme S and any integer d, `isZero_rightDerivedPlus_pushforward_twistOver_of_ne` gives vanishing of the q-th higher direct image of 𝒪(d) except possibly in degrees 0 and n. For natural q, `isZero_rightDerivedPlus_pushforward_twistOver_vanishing` gives vanishing whenever neither q=0 with d≥0 nor q=n with d<0 holds. In particular the degree-zero image vanishes for d<0 when n>0 (`isZero_rightDerivedPlus_pushforward_twistOver_zero_of_neg`).

The calculation (`isZero_rightDerivedPlus_pushforward_twistOver_of_isZero`, which takes the vanishing over every coefficient ring as a hypothesis) transports vanishing of `H^q` on the Proj of a polynomial ring (`isZero_Hgroup_twistingSheaf_of_isZero`) to the base-change model over `Spec R` and over an affine scheme (`isZero_Hgroup_twistOver_specOf_of_isZero`, `isZero_Hgroup_twistOver_of_isAffine_of_isZero`), and checks the higher direct image on an affine open cover of the base; the hypothesis is then supplied by the computation of the cohomology of the twists over a ring; the degrees below 0 and above n come from `isZero_rightDerivedPlus_pushforward_twistOver` of the module `Vanishing`. This leaves the actual identifications of the potentially nonzero rows separate. The module docstring also lists a separate statement of the vanishing over an affine base; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XW](https://stacks.math.columbia.edu/tag/01XW) | `isZero_rightDerivedPlus_pushforward_twistOver_of_ne` | the vanishing row, whole: R^q f_* 𝒪(d) = 0 for every q ≠ 0, n, every scheme S, every n and every integer d. The q = 0 row is ProjectiveSpaceHigherDirectImage.baseDegreeSheafIsoRightDerivedPushforwardTwistOver in ...DegreeZeroRow; the q = n row is ...rightDerivedPlusTopIsoDualBaseDegreeSheaf in ...TopDegreeRowGeneral, for every twist d over an arbitrary base. The whole display, its three rows in one statement at n >= 1, is ...rightDerivedPlusPushforwardTwistOverDisplay in ...Display |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 XI 1.1 | `isZero_rightDerivedPlus_pushforward_twistOver_vanishing` | partial |
| EGA | II 4.2.7 | `isZero_rightDerivedPlus_pushforward_twistOver_zero_of_neg` | special case |
| SGA | 6 VI 2.8 | `isZero_rightDerivedPlus_pushforward_twistOver_zero_of_neg` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/MiddleVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing.isZero_rightDerivedPlus_pushforward_twistOver_of_isAffine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
