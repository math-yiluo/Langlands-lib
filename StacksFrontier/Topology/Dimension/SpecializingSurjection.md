# Dimension bounds from lifting specialization chains

Module `StacksFrontier.Topology.Dimension.SpecializingSurjection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous map f : X → Y into a sober space Y that lifts specializations or generalizations, the file compares Mathlib's Krull dimensions `topologicalKrullDim`, the Krull dimensions of the posets of irreducible closed subsets. Sobriety of Y is written `[QuasiSober Y] [T0Space Y]`; lifting is Mathlib's `SpecializingMap` or `GeneralizingMap`.

`TopologicalSpace.IrreducibleCloseds.closureSingleton` packages the closure of a point as an irreducible closed subset, with the simp lemma `coe_closureSingleton`.

## Main results

- `Topology.specializes_succ_castSucc_of_isGenericPoint`: the generic points of the members of a strict chain of irreducible closed subsets form a specialization chain, each specializing to the one before.
- `Topology.exists_chain_of_generalizingMap` lifts a chain of points y₀, …, yₙ of Y with yᵢ₊₁ ⤳ yᵢ along a generalizing f, starting from a given point over y₀; the specializing case is a private lemma that starts from a point over yₙ. `Topology.exists_lift_specializes_chain` combines them: for a surjective f that is specializing or generalizing, every such chain lifts to a specialization chain of X over it. No continuity is needed here.
- `Topology.closureSingleton_lt_closureSingleton_of_isGenericPoint`: for continuous f and T₀ space Y, the closures of the lifted points of a chain of generic points form a strict chain; equal closures would force equal images.
- `Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap`: for a continuous surjection f with either lifting property and Y sober, dim Y ≤ dim X (Tag 02JF). A strict chain of irreducible closed subsets of Y is replaced by its generic points, the point chain is lifted, and the closures of the lifted points give a chain of X of the same length.
- `Topology.topologicalKrullDim_le_height_closureSingleton_of_specializingMap`: if f is continuous and specializing, Y is sober and f(x₀) is a generic point of all of Y, then dim Y is at most the height of the closure of x₀. Surjectivity is not assumed: the generic point of Y specializes to the generic point of the largest member of the chain, this specialization lifts to one starting at x₀, and the chain lifted from its end lies in the closure of x₀.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02JF](https://stacks.math.columbia.edu/tag/02JF) | `topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/SpecializingSurjection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
