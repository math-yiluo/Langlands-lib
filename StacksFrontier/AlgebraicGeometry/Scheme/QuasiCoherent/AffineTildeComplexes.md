# Pulling back complexes of associated sheaves

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTildeComplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given f : R ⟶ S, `AlgebraicGeometry.tildePullbackComplexIso` identifies degreewise pullback along `Spec.map f : Spec S ⟶ Spec R` of a ℤ-graded cochain complex of associated sheaves, naturally, with the associated-sheaf complex of the degreewise scalar extension `S ⊗[R] M`. It applies the isomorphism `pullbackTildeIso` for individual modules degreewise, without assuming flatness; a local instance records that extension of scalars is additive.

`Stacks.DerivedPullback.mapHomologicalComplexCompFactors` shows that if a functor H out of cochain complexes factors through the homotopy category, then so does its precomposition with the degreewise functor of an additive G, through the induced functor on homotopy categories. Neither declaration concerns derived pullback or derived tensor products.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 6.4.4 | `tildePullbackComplexIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineTildeComplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
