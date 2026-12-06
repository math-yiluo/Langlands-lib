# Finiteness of a closed set of closed points

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointSupport.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian scheme X, `finite_of_isClosed_of_forall_isClosed_singleton` proves that a closed subset Z ⊆ X whose points are all closed in X is finite. The subspace Z is discrete by an imported closed-point criterion and compact, as a subspace of a Noetherian space; a compact discrete space is finite. The closedness of Z, not just closedness of its individual points, is part of the hypothesis.

The results on abelian sheaves on the small étale site and on residue fields at closed points that the module docstring announces are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.2.2 | `finite_of_isClosed_of_forall_isClosed_singleton` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/ClosedPointSupport/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SmallEtale.isGrothendieckAbelian_sheaf_succ`, `AlgebraicGeometry.epi_of_surjective_etaleStalkMap`, `AlgebraicGeometry.isSepClosed_residueField_of_isClosed`, `AlgebraicGeometry.isZero_of_forall_isZero_etaleStalk`, `AlgebraicGeometry.preservesFiniteLimits_etaleStalkPresheafFunctor`, `AlgebraicGeometry.supportSheaf_eq_smallEtale_supportSheaf`, `AlgebraicGeometry.supportSheaf_subset_of_mono`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
