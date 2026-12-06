# Invertibility of twists on Proj

Module `StacksFrontier.AlgebraicGeometry.TwistFlatness.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded ring `𝒜 : ℕ → σ`, `iSup_ratioOpen` shows that the standard opens D₊(fg) of `Proj 𝒜` with f and g homogeneous and deg f = deg g + d have union the ratio locus W_d (`ProjShared.ratioLocus 𝒜 d`, Tag 01MU).

`isInvertible_twistingSheaf_of_ratioLocus_eq_top`: if W_d is all of `Proj 𝒜`, then 𝒪(dn) is invertible for every integer n. The ratio trivializations of 𝒪(dn) on the opens D₊(fg) then cover `Proj 𝒜`, and a sheaf trivialized on an open cover is invertible.

`isInvertible_twistingSheaf_of_adjoin_degree_one`: if `𝒜 1` generates `S` over `𝒜 0`, every twist 𝒪(n) is invertible, since then W_1 is everything.

Invertibility is the library's `Stacks.SheafOfModules.IsInvertible`. The module docstring also announces that the twist functor is an equivalence and preserves short exact sequences; those results are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.2.5 | `isInvertible_twistingSheaf_of_ratioLocus_eq_top` | Second assertion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistFlatness/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistFlatness.isEquivalence_twistFunctor_of_adjoin_degree_one`, `Stacks.AlgebraicGeometry.TwistFlatness.isEquivalence_twistFunctor_of_ratioLocus_eq_top`, `Stacks.AlgebraicGeometry.TwistFlatness.isInvertible_twistingSheaf_of_commonDegreeCover`, `Stacks.AlgebraicGeometry.TwistFlatness.preservesMonomorphisms_twistFunctor_of_adjoin_degree_one`, `Stacks.AlgebraicGeometry.TwistFlatness.shortExact_map_twistFunctor_of_adjoin_degree_one`, `Stacks.AlgebraicGeometry.TwistFlatness.shortExact_map_twistFunctor_of_ratioLocus_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
