# Geometric irreducibility tested over a separable closure

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X over a field k with a chosen separable algebraic closure kₛ, `AlgebraicGeometry.geometricallyIrreducible_tfae_of_isSepClosure` makes these conditions equivalent: X is geometrically irreducible; X_{k'} is irreducible for every finite separable extension k'/k; and X_{kₛ} is irreducible.

The finite-extension tests descend to each nonempty affine open after base change, where the ring criterion gives geometric irreducibility. Conversely an irreducible base change over a separably closed field is geometrically irreducible there, and geometric irreducibility is detected after a field extension. No finite-type assumption is needed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [038I](https://stacks.math.columbia.edu/tag/038I) | `geometricallyIrreducible_tfae_of_isSepClosure` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.5.9 | `geometricallyIrreducible_tfae_of_isSepClosure` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleSeparableClosure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
