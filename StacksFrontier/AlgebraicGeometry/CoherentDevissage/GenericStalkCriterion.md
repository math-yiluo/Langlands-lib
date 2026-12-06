# Dévissage using length-one generic stalks

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.GenericStalkCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a Noetherian scheme and P a property of `𝒪_X`-modules such that:

1. in every short exact sequence of coherent modules, if two of the three terms have P then so does the third;
2. for every closed immersion `i : Z ⟶ X` with Z integral and every generic point ξ of its range, there is a coherent module 𝒢 with P 𝒢, support equal to the range of i, and stalk `𝒢_ξ` killed by the maximal ideal of `𝒪_{X,ξ}` and of length one over it.

`property_of_isCoherent_of_generic_stalk`: if moreover P holds for the zero module `⊤_ X.Modules`, then P holds for every coherent module.

`property_of_isCoherent_of_generic_stalk_of_nonempty` (Tag 01YI): the same conclusion when X is nonempty, with no hypothesis on the zero module. The test module for the closure of a point has P, and two-out-of-three then gives P on the zero module. Without nonemptiness the statement fails: on the empty scheme, (1) and (2) hold for the property that is always false.

Proof: the private lemma `property_of_supp_subset_of_generic_stalk` shows, by well-founded induction on closed subsets T that are irreducible, that P holds for every coherent module supported in T. Each step applies the irreducible-support criterion, with the test module at the generic point of T and the induction hypothesis for direct images of ideals on integral closed subschemes with strictly smaller range. The ideal-pushforward criterion for coherent modules then concludes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YI](https://stacks.math.columbia.edu/tag/01YI) | `property_of_isCoherent_of_generic_stalk_of_nonempty` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/GenericStalkCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
