# Geometric irreducibility of generic components after a finite étale cover

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyIrreducible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be locally of finite type and quasi-compact with Y irreducible. `exists_nonemptyOpen_finiteEtale_cover_geometricallyIrreducible_genericFiber` gives a nonempty open V ⊆ Y and a finite étale surjection Y′ → V with Y′ affine and irreducible. The induced map X′ = Y′ ×_Y X → X_V = V ×_Y X is also finite étale surjective and sits in the base-change square over Y′ → V. For each generic point of Y′, every irreducible component of the fibre of X′ → Y′, with reduced induced scheme structure, is geometrically irreducible over the generic residue field.

The proof starts on a nonempty affine open Spec A of Y with function field K and takes, by Tag 054R, a finite separable extension K′ = K(α) over which the components of the generic fibre are geometrically irreducible. Clearing denominators in the minimal polynomial of α gives a monic Q over A; B = A[T]/(Q) is finite over A with generic fibre the field K′, so Spec B is irreducible, and it is étale over the generic point, hence after inverting one element of A, which cuts out V. The generic fibre of the base change is, as an arrow, the base change of the generic fibre to K′, where Tag 054R applies. The result concerns the components of the generic fibre, not geometric irreducibility of the entire generic fibre or of the fibres at all points.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0551](https://stacks.math.columbia.edu/tag/0551) | `exists_nonemptyOpen_finiteEtale_cover_geometricallyIrreducible_genericFiber` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricallyIrreducible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
