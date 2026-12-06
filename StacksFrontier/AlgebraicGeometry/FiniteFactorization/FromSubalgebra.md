# Basic opens, section restrictions and an affine closed-immersion test

Module `StacksFrontier.AlgebraicGeometry.FiniteFactorization.FromSubalgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes g : Y ⟶ Z, an open U of Z and an open V of Y equal to g⁻¹U (given as two inclusions), `preimage_basicOpen_appLE` computes the inverse image of the basic open of r ∈ Γ(Z, U) as the basic open of the image of r under the section map `g.appLE U V`. The lemma `appLE_restrict` shows that restricting the source and target opens commutes with these section maps. Two lemmas on maps of commutative rings: `surjective_comp` composes surjections, and `surjective_of_comp_isIso` cancels a trailing isomorphism from a surjective composite.

If Z is an affine open of the target of h : X ⟶ Y, h⁻¹Z is affine and the map on sections over Z is surjective, `isClosedImmersion_morphismRestrict` proves that the restriction of h over Z is a closed immersion. The proof applies the affine closed-immersion criterion after comparing the section map over Z with the global map of the restriction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteFactorization/FromSubalgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 5 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
