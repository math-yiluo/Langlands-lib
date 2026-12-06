# The flattening situation under restriction and strict transform

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.BlowupIntegralFibresSituation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.FlatteningSituation` bundles the standing data of Tag 0811: a quasi-compact quasi-separated base S, an affine flat morphism f : X → S of finite presentation with geometrically integral fibres, a quasi-coherent module F of finite type on X, and a quasi-compact open U of S such that F is of finite presentation on f⁻¹(U) and, near every point x over U that is generic in its fibre, free of some finite rank (field `free_at_generic`). This last field is a strengthening of the source's flatness hypothesis; the derivation of freeness from flatness, announced in the module docstring, is not in this file. `problem` is the strict-transform problem of Tag 080Y for the property `FreeOnSurjectiveOpen`, and `IsSolvable` is its solvability: some U-admissible centre makes the strict transform finite locally free on an open surjecting onto the blowup.

Two operations produce new situations:

- `restrict W hW`, for a quasi-compact open W of S, is the base change over W with U replaced by its preimage. Finite presentation over the distinguished open passes by `AlgebraicGeometry.isFinitePresentation_restrict_of_le` (a module of finite presentation over an open A pulls back to one of finite presentation over any open mapping into A), and freeness at generic points by `AlgebraicGeometry.fibre_subset_closure_of_pullback`: a point of a base change that is generic in its fibre lies over a point generic in its fibre. `fibre_subset_closure_pullback_of_isOpenImmersion` is the converse when the base change is along an open immersion.
- `transform C hC hCU`, for an ideal sheaf C with finitely presented closed subscheme and support disjoint from U, replaces S by the blowup along C, X by the strict transform and F by the strict transform of F. Since f is flat the strict transform of X is the whole base change (`isIso_strictTransform_subschemeι`, Tag 080F part (1)), and over the preimage of U the strict transform of F is the pulled-back module, because the exceptional divisor does not meet it (`mem_exceptionalComplement_of_mem_preimage`).

`exists_point_of_strictTransform` and `mem_and_fibre_subset_closure_pullback` send a generic point of a fibre over the distinguished open of the new situation to such a point of the old one, carrying freeness of any rank; consequently `freeAtPointOfRank_restrict` and `freeAtPointOfRank_transform` keep a constant generic rank. `isSolvable_restrict` and `isSolvable_transform` (the module docstring lists `problem_restrict` and `problem_transform` instead, which the file does not contain) record that solvability of the new situation is solvability of the corresponding operation on the problem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresSituation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
