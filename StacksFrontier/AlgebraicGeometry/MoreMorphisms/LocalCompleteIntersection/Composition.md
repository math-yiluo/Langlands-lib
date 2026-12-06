# Composition and restriction of local complete intersection morphisms

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Local complete intersection morphisms of schemes are closed under composition and restriction to compatible pairs of source and target opens.

- `isLocalCompleteIntersectionMorphism_comp` gives the local complete intersection property of f ≫ g when both morphisms have it.
- `isLocalCompleteIntersectionMorphism_of_isOpenImmersion` gives the property for every open immersion, using its Koszul-regularity.
- `isLocalCompleteIntersectionMorphism_resLE` restricts a local complete intersection morphism to an open V in the target and any source open contained in its inverse image. The proof composes with the source inclusion and cancels the smooth target inclusion.
- `smooth_affineSpace_over` shows that relative affine space in finitely many coordinates is smooth over any scheme. It uses base change from the polynomial algebra over the integers. `isKoszulRegularImmersion_comp_iso` transports Koszul-regularity of an immersion across an isomorphism of its source.

For composition, take a Koszul-regular immersion of a neighbourhood into a scheme smooth over the intermediate base and shrink that smooth scheme to an affine open over the second factorization's neighbourhood. Its immersion into relative affine space is regular because both schemes are smooth over that neighbourhood. Flat base change of the second Koszul-regular immersion and composition of Koszul-regular immersions then give a single immersion into an ambient scheme smooth over the final base.

Composition is Tag 069J for the predicate of Tag 069F. The construction uses Tag 04II, Tag 067U, Tag 067P, and Tag 067Q. The open immersion and restriction arguments use Tag 069L and Tag 069M. Tag 067U takes the place of the independence of the chosen factorization (Tag 069G), which the proof does not use.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [069J](https://stacks.math.columbia.edu/tag/069J) | `isLocalCompleteIntersectionMorphism_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
