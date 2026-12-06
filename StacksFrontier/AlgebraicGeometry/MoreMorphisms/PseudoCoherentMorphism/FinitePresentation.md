# Flat morphisms locally of finite presentation are pseudo-coherent

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentMorphism.FinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves one implication between pseudo-coherence and local finite presentation for morphisms of schemes.

- `pseudoCoherent_of_flat_of_locallyOfFinitePresentation` (Tag 0695, instance): if `f : X ⟶ S` is flat and locally of finite presentation, then `f` is pseudo-coherent.

The proof is affine-local: on every pair of affine opens `U ≤ f⁻¹ V` the map `Γ(S, V) → Γ(X, U)` is flat and of finite presentation, hence pseudo-coherent by `RingHom.PseudoCoherent.of_flat_of_finitePresentation`, the pseudo-coherence half of Tag 067J. Since `PseudoCoherent` is the affine-local property attached to pseudo-coherent ring maps, this suffices.

The converse, that a pseudo-coherent morphism is locally of finite presentation without any flatness, is Tag 0682 and lives in another file (`locallyOfFinitePresentation_of_pseudoCoherent`). Schemes lie in one universe `u`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0695](https://stacks.math.columbia.edu/tag/0695) | `pseudoCoherent_of_flat_of_locallyOfFinitePresentation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/FinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
