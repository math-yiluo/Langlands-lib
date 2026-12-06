# Relative dimension on an open subscheme

Module `StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.OpenPieceDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dimension function `δ` on a scheme S, a morphism `f : X ⟶ S`, an open U of X with inclusion `U.ι`, and a point x of U, `Stacks.Chow.relativeDimension_opensι_comp` proves `relativeDimension δ (U.ι ≫ f) x = relativeDimension δ f (U.ι.base x)`. The base value δ(f(x)) is the same in both expressions, and the residue field map of `U.ι` at x is an isomorphism compatible with the base residue field, so the transcendence-degree contributions agree. The statement is pointwise, uses `Cardinal.toNat` for the transcendence-degree contribution, and assumes no finite-type condition on f.

The module docstring also announces the equality of delta-dimensions of an irreducible closed subset of U and of its closure in X; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/BivariantDisjoint/OpenPieceDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Chow.deltaDimension_opensι_comp`, `Stacks.Chow.isGenericPoint_opensIrreducibleClosure`, `Stacks.Chow.opensIrreducibleClosure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
