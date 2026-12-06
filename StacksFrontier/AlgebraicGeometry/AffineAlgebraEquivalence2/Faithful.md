# Faithfulness of the structure-algebra map for an affine target

Module `StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.Faithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism u : X ⟶ Y of schemes over S and an open V in S, `resLEOver` restricts u to the preimages of V. The theorem `resLEOver_appTop` identifies its map on global sections with the component over V of the induced map on pushed-forward structure sheaves, using the canonical open-subscheme identifications.

If Y is affine over S, `left_eq_of_pushforwardAlgebraMap_eq` proves that equal algebra maps force equal underlying scheme morphisms, and `eq_of_pushforwardAlgebraMap_eq` gives equality in `Over S`. Over an affine open of S the target preimage is affine, so the restrictions agree by their global sections; these local equalities glue over the affine opens. X need not be affine over S.

The module docstring also announces that the pushforward functor is faithful; that statement is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/Faithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.faithful_affinePushforwardAlgebraFunctor`, `Stacks.AffineAlgebraEquivalence.faithful_affineQuasicoherentPushforwardFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
