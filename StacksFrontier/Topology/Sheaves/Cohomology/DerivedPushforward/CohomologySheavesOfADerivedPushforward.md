# Cohomology sheaves of an unbounded derived pushforward

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.CohomologySheavesOfADerivedPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`) and K an object of the unbounded derived category D(𝒪_X), with standard models of the derived categories (a local instance). `derivedPreimageCohomologyPresheaf f K i` is the presheaf of 𝒪_Y-modules V ↦ H^i(V, Rf_*K), the degree-i cohomology of the derived sections presheaf of Rf_*K, with its restriction maps.

- `preimageCohomologyEvaluationIso`: its value on an open V is H^i(f⁻¹V, K), as a natural isomorphism of functors of K, built from the isomorphism RΓ(V, Rf_*K) ≅ RΓ(f⁻¹V, K) (`derivedSectionsPushforwardIso`).
- `higherDirectImageIsoSheafifyPreimageCohomology`: the i-th cohomology sheaf of Rf_*K is the sheafification of that presheaf, naturally in K. It is the general fact that sheafifying the cohomology presheaf of a complex gives its cohomology sheaf, at Rf_*K.

The local instance `isGrothendieckAbelian_moduleSheaves` records that sheaves of 𝒪_Y-modules form a Grothendieck abelian category. The module docstring also announces H^i(f⁻¹V, K) ≅ H^i(V, Rf_*K) as a separate statement; in the file it is available only on the values of the presheaf.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D5X](https://stacks.math.columbia.edu/tag/0D5X) | `preimageCohomologyEvaluationIso` | values on opens |
| [0D5X](https://stacks.math.columbia.edu/tag/0D5X) | `higherDirectImageIsoSheafifyPreimageCohomology` | associated sheaf |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.4.1 | `isGrothendieckAbelian_moduleSheaves` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/CohomologySheavesOfADerivedPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.UnboundedHigherDirectImage.preimageCohomologyIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
