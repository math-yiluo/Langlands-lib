# Étale morphisms preserve the local dimension of the underlying space

Module `StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that an étale morphism of schemes `f : U ⟶ V` preserves the topological Krull dimension at a point: `stacksTopologicalKrullDimAt U u = stacksTopologicalKrullDimAt V (f u)`. The argument is topological and is carried out once for continuous maps between quasi-sober T0 spaces.

## Main results

- `topologicalKrullDim_le_of_continuous_of_specializes_injective`: a continuous map `f` from a quasi-sober space to a T0 space that is injective on specialisations (`x ⤳ y` and `f x = f y` imply `x = y`) has a source whose Krull dimension is at most that of the target. The helper `closureSingleton_lt_of_specializes_injective` says such a map turns a strict specialisation into a strict inclusion of the closures of the image points.
- `topologicalKrullDimAt_eq_of_isOpenMap_of_specializes_injective`: a continuous open map between quasi-sober T0 spaces that is injective on specialisations and lifts generalisations preserves the local Krull dimension at every point.
- `topologicalKrullDimAt_eq_of_etale`: the statement for an étale morphism of schemes.

## Proof

The local dimension at a point is an infimum, over open neighbourhoods, of their Krull dimensions. For `≤`, the preimage of a neighbourhood of `f x` is compared with it: a chain of irreducible closed sets is sent, through generic points, to a chain of closures of points. For `≥`, the image of a neighbourhood is open, the restricted map onto it is surjective and generalizing, and `topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap` bounds the dimension. For an étale morphism, injectivity on specialisations comes from the discreteness of fibres, via `locallyQuasiFinite_of_etale`, and lifting of generalisations from flatness.

## Watch for

The dimension is the topological one of the underlying space near the point, not the Krull dimension of the local ring. The file's comments describe the topological theorem as the purely topological content of Tag 04N4.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04N4](https://stacks.math.columbia.edu/tag/04N4) | `topologicalKrullDimAt_eq_of_etale` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Germs/EtaleLocalDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
