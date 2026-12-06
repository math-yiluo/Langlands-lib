# Syntomic morphisms and flat local complete intersections

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Syntomic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Syntomic morphisms of schemes are precisely the flat local complete intersection morphisms.

- `isLocalCompleteIntersectionMorphism_of_syntomic` proves the local complete intersection property from syntomicity. `flat_and_isLocalCompleteIntersectionMorphism_of_syntomic` includes the flatness conclusion.
- `syntomic_of_flat_of_isLocalCompleteIntersectionMorphism` goes from flatness and the local complete intersection condition to syntomicity.
- `syntomic_iff_flat_and_isLocalCompleteIntersectionMorphism` combines the implications for any scheme morphism.

In the forward proof, an affine source neighbourhood over an affine target open immerses into relative affine space. Its map to the original target is syntomic and factors through an ambient scheme smooth over the target. The regular immersion criterion makes the immersion regular and hence Koszul-regular. In the converse proof, flatness and the local complete intersection property pass to affine restrictions. The maps of sections on those charts are flat local complete intersection homomorphisms and therefore syntomic.

The equivalence covers conditions (1) and (2) of Tag 069K. The forward proof uses Tag 01UL for flatness, Tag 04II for the immersion, and Tag 067T and Tag 063K for regularity. The converse uses Tag 07DB and Tag 07D3, and the restriction to affine charts rests on Tag 069J, Tag 069L and Tag 069M.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [069K](https://stacks.math.columbia.edu/tag/069K) | `flat_and_isLocalCompleteIntersectionMorphism_of_syntomic` | (2) ⇒ (1): a syntomic morphism is flat and a local complete intersection morphism |
| [069K](https://stacks.math.columbia.edu/tag/069K) | `syntomic_iff_flat_and_isLocalCompleteIntersectionMorphism` | the equivalence of (1) and (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Syntomic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
