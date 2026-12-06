# Derived internal Hom from a bounded-above projective complex

Module `StacksFrontier.Homology.HomComplex.ProjectiveRHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring with a chosen derived category `D(R)` of `R`-modules (modules in the universe of `R`). The structure `ProjectiveHomComparison R` packages three fields: for a cochain complex `P` of projective modules that is strictly bounded above (`P.IsStrictlyLE d`) and an arbitrary complex `L`, an isomorphism `iso` in `D(R)` between the derived internal Hom `RHom(P, L)` of the fixed adjunction `derivedHomAdjunction` and the image of the module-valued Hom complex `HomComplexR R P L`; its naturality in both variables (`naturality`, contravariant in `P`, covariant in `L`, for the maps `HomCxMap` of Hom complexes); and, when the target is K-injective, its equality with the defining comparison `homIso` of the adjunction (`iso_eq_homIso`).

The main result `projectiveHomComparison` (Stacks 0A66) constructs such a structure. A bounded-above complex of projectives is K-projective; for K-projective `P`, postcomposition with a quasi-isomorphism `L → L'` on `Hom^•(P, -)` is again a quasi-isomorphism, shown through the cohomology classes of Hom complexes. The comparison is then transported from `homIso` along a chosen K-injective resolution of `L`; naturality uses that maps between K-injective complexes in `D(R)` lift to complexes.

## Watch for

- This is a comparison of objects of `D(R)`, not of their individual cohomology groups.
- The value of the comparison depends on a chosen resolution and is opaque; only the three fields are available.
- The module docstring also announces a version in an independent module universe and two auxiliary results that are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A66](https://stacks.math.columbia.edu/tag/0A66) | `projectiveHomComparison` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/ProjectiveRHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 28 are kept. The 3 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedHom.ProjectiveHomComparison.quasiIso_homCxMap`, `StacksDraft.DerivedHom.ProjectiveHomComparison.resolution_comparison`, `StacksDraft.DerivedHom.projectiveHomComparisonULift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
