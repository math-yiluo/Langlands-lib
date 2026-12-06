# Affine morphisms descend to a stage

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Affineness of a morphism between schemes over one stage of a cofiltered system can be detected at a later stage if it holds after pullback to the limit.

`AlgebraicGeometry.exists_isAffineHom_of_isLimit` assumes affine transition maps and a limit cone. The starting base stage, source, and target of the morphism must be quasi-compact and quasi-separated. If the base-changed morphism over the limit is affine, the theorem gives a stage with an arrow to the starting stage at which the pulled-back morphism is affine.

The proof takes a finite affine cover of the original target and considers the inverse images in the source. The limit of the later inverse images is affine for each chart. The scheme-level descent of affineness applies to these quasi-compact opens, and cofilteredness gives one stage at which every chart works.

`AlgebraicGeometry.nonempty_isColimit_sections_baseChange` also identifies the sections of the limit base change of an affine scheme over a stage with the filtered colimit of the sections of its stage base changes. Ring helpers record that elements come from stages, vanishing descends, and algebra generators persist under pushout. The two colimit helpers, `ring_colimit_surjective` and `ring_colimit_eventually_zero`, are for a ring diagram indexed by a nonempty directed partial order and assume, as an instance argument, that the forgetful functor to types preserves its colimit.

The descent theorem assumes an essentially small index category relative to the scheme universe, with independent object and arrow universes. It gives the limit-to-stage assertion of Tag 01ZN.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZN](https://stacks.math.columbia.edu/tag/01ZN) | `exists_isAffineHom_of_isLimit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
