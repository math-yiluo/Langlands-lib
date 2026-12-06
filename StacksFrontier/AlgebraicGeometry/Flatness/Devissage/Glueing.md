# Transporting one-step dévissage through elementary étale neighbourhoods

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Glueing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a one-step dévissage at x and compatible elementary étale neighbourhoods of its smooth target point and base point, `exists_oneStepDevissageAt_of_etaleNeighborhood` constructs the data of Tag 05HE. After a further elementary étale neighbourhood of the new base point it gives a new elementary étale neighbourhood of x, with a one-step dévissage of the pulled-back module. The new smooth scheme is an open of the corresponding fibre product; the closed scheme squares with both the finite map and the old closed immersion are pullbacks, and the new module is identified with the pullback of the old one.

The lemma `smooth_of_etale_square`, which shows that h is smooth whenever v ≫ g = h ≫ u with v and u étale and g smooth, supplies smoothness of the comparison morphism between the original neighbourhoods. The residue fields at the distinguished points are unchanged by elementary neighbourhoods, so the original purely transcendental extension gives the relative algebraic-closedness used to choose a geometrically irreducible fibre open. After spreading out that neighbourhood and shrinking to an affine open, the proof base-changes the original dévissage and lifts the étale change of the closed scheme across the closed immersion. Étale invariance of the relevant dimensions and the affine base-change identification verify the module and support conditions.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HE](https://stacks.math.columbia.edu/tag/05HE) | `exists_oneStepDevissageAt_of_etaleNeighborhood` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Glueing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
