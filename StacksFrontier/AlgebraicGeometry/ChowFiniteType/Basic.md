# Chow modifications by Noetherian approximation

Module `StacksFrontier.AlgebraicGeometry.ChowFiniteType.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_isSeparated_finitePresentation_model_of_isLimit` descends a separated morphism of finite presentation over the limit of a cofiltered system of Noetherian schemes with affine transitions. The model at some stage is separated and of finite presentation, and the original morphism is isomorphic over the limit to its pullback. A finite-presentation model descends first; separatedness then holds after a further transition. `hasChowModification_of_isLimit_of_isNoetherian` applies Chow's lemma to the stage model and pulls back its modification along the limit projection. Here a Chow modification is a proper surjection from a scheme admitting an immersion into projective space over the base.

For a quasi-compact, quasi-separated base, `hasChowModification_of_finitePresentation_of_isOneAffineOpenStep` obtains the Noetherian system using absolute approximation, assuming `IsOneAffineOpenStep`: a finite-type approximation of a quasi-compact open extends cofinally when one affine open is adjoined. `hasChowModification_of_isOneAffineOpenStep` extends to separated finite-type morphisms: factor the morphism through a closed immersion into a separated finite-presentation morphism and restrict its modification to that closed subscheme.

`exists_isProper_baseChange_of_isLimit_of_isOneAffineOpenStep` uses this to descend properness to a stage of an essentially small cofiltered system with affine transitions when the morphism at the starting stage is separated and locally of finite type and its limit pullback is proper. The starting base, source, and target are quasi-compact and quasi-separated. This version does not require a Noetherian starting stage, but it assumes the one-affine-open step and separatedness at that stage.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05LZ](https://stacks.math.columbia.edu/tag/05LZ) | `AlgebraicGeometry.HasChowModification` | the displayed diagram, as the predicate HasChowModification |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChowFiniteType/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
