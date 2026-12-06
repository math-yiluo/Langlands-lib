# Mapping an exact pairing by a monoidal functor

Module `StacksFrontier.CategoryTheory.Monoidal.Rigid`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a monoidal functor `F : C ⥤ D` (`F.Monoidal`) and an exact pairing of X and Y, `CategoryTheory.ExactPairing.stacksMap F X Y` is an exact pairing of `F.obj X` and `F.obj Y`. Its coevaluation is `ε F ≫ F.map (η_ X Y) ≫ δ F X Y` and its evaluation `μ F Y X ≫ F.map (ε_ X Y) ≫ η F`, as `ExactPairing.map_coevaluation` and `ExactPairing.map_evaluation` record. The two zigzag identities follow by applying F to those of X and Y and using the compatibility of F with the associator and unitors.

The module docstring also announces further results on duals (a criterion through jointly faithful families of functors, retracts, internal Homs) that are not in the file. The table's entry for Tag 0FFS is Mathlib's `ExactPairing.tensor`, recorded in a comment of the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FFS](https://stacks.math.columbia.edu/tag/0FFS) | `CategoryTheory.ExactPairing.tensor` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/Rigid.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.ExactPairing.retractOfCoevaluationFactors`, `CategoryTheory.ExactPairing.retractOfCoevaluationFactors_r`, `CategoryTheory.rightDualIsoIhomUnit`, `CategoryTheory.tensorRightIhomAdjunction`, `Stacks.ExactPairing.ofJointlyFaithful`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.ExactPairing.map` is `CategoryTheory.ExactPairing.stacksMap` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
