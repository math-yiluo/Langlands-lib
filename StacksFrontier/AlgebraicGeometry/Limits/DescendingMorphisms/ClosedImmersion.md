# Closed immersions descend to a stage

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.ClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A locally finite type morphism over a stage of an inverse system can be recognized as a closed immersion at a later stage once its base change to the limit is a closed immersion.

`AlgebraicGeometry.exists_isClosedImmersion_baseChange_of_isLimit` assumes a cofiltered system with affine transitions and a limiting cone. The starting base stage and the source and target of the original morphism are quasi-compact and quasi-separated. The theorem gives an arrow to the starting stage along which the base change of the morphism is a closed immersion.

Affineness first descends to a stage, so a finite affine cover of the target reduces the proof to maps between affine schemes. Surjectivity on the limit's section rings puts each of finitely many algebra generators in the image at a later stage. Filteredness gives a common stage for the generators, where they still generate by base change, and then one stage for all the charts.

The index category is essentially small in the scheme universe, with independent universes for its objects and arrows. This is the limit-to-stage assertion of Tag 01ZP.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZP](https://stacks.math.columbia.edu/tag/01ZP) | `exists_isClosedImmersion_baseChange_of_isLimit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/ClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
