# K-flat complexes compute the derived pullback

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Unconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`). `isIso_derivedPullbackComparison_app_of_kFlat` proves that for every complex K of 𝒪_Y-modules that is K-flat (`KFlatComplex Y K`) the canonical comparison Lf^*K ⟶ f^*K of the derived pullback `derivedPullback f` with degreewise pullback is an isomorphism in D(𝒪_X), at arbitrary models `HasDerivedCategory` of the two derived categories. There is no hypothesis on f. The proof applies the general fact that the comparison of a left derived functor is invertible on a resolving class, with the K-flat resolutions (`hasResolutions_isKFlat`) and the fact that pullback inverts quasi-isomorphisms between K-flat complexes (`pullbackInvertsQuasiIso_isKFlat`).

A comment at the end of the file names `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback` and `derivedPullbackComparison`, defined elsewhere, as the derived pullback functor and comparison of Tag 06YJ. The module docstring also announces the absoluteness of Lf^* as an instance; the file does not contain it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YJ](https://stacks.math.columbia.edu/tag/06YJ) | `isIso_derivedPullbackComparison_app_of_kFlat` | computation on K-flat complexes |
| [06YJ](https://stacks.math.columbia.edu/tag/06YJ) | `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback` | the derived pullback functor |
| [06YJ](https://stacks.math.columbia.edu/tag/06YJ) | `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison` | canonical comparison |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/Unconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.KFlatDerivedPullback.comp_isLeftDerivedFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
