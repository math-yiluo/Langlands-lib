# Dense open isomorphisms from birational morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.DenseOpenIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A birational morphism restricts to an isomorphism of dense opens under suitable finiteness hypotheses.

`exists_dense_opens_isIso_resLE_of_isBirational` takes a birational f : X ⟶ Y with finitely many irreducible components on both sides. It assumes either that f is locally of finite type and Y is reduced, or that f is locally of finite presentation. It gives dense opens U ⊆ X and V ⊆ Y with U ⊆ f⁻¹V such that the restriction U ⟶ V is an isomorphism.

At each generic point of X, local extension realizes the inverse stalk map as a morphism from a neighbourhood in Y. Local uniqueness of morphisms with the same stalk map lets the proof shrink to an open immersion near the source generic point. Pairwise disjoint neighbourhoods of the target generic points let these local open immersions combine into an open immersion whose domain and image contain the respective generic points.

With the same hypotheses and structure maps sX : X ⟶ S and sY : Y ⟶ S satisfying f ≫ sY = sX, `birationalOver_of_isBirational` gives `Scheme.BirationalOver sX sY`. It equips the dense-open isomorphism with compatibility over S by applying the equation for f to the two open inclusions.

## Watch for

The last result gives a partial isomorphism over S. The dominant-rational-map formulation of the final assertion of Tag 0BAC, using Tag 0A20, is separate.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BAC](https://stacks.math.columbia.edu/tag/0BAC) | `exists_dense_opens_isIso_resLE_of_isBirational` | dense open isomorphism |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/DenseOpenIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
