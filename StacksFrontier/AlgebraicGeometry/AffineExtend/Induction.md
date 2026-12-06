# Extending finite-type quasi-coherent submodules from quasi-compact opens

Module `StacksFrontier.AlgebraicGeometry.AffineExtend.Induction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a quasi-separated scheme, `quasiCompact_ι` shows that the inclusion of a quasi-compact open is quasi-compact. Let F be quasi-coherent and `N₀ ⊆ F` quasi-coherent and of finite type after restriction to a quasi-compact open U. `exists_submodule_obj_eq_of_finset` extends those properties to the union of U with a finite family of affine opens, preserving every section submodule on opens inside U. The induction applies the two-open extension at each step; quasi-separatedness ensures compactness of the intersection with the affine open.

If X is also quasi-compact, `exists_finset_affineOpens_iSup_eq_top` gives a finite affine cover, so `exists_submodule_obj_eq_of_qcqs` gives a global quasi-coherent finite-type submodule agreeing with `N₀` inside U. For an initial submodule given only on U, `exists_isFiniteType_submodule_restrictTo_eq_of_qcqs` starts with its co-restriction and returns a global submodule whose restriction equals the given one. This is an extension theorem for submodules of a fixed F.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PF](https://stacks.math.columbia.edu/tag/01PF) | `exists_isFiniteType_submodule_restrictTo_eq_of_qcqs` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.4.6 | `exists_isFiniteType_submodule_restrictTo_eq_of_qcqs` | qcqs case |
| EGA | I 9.4.3 | `exists_isFiniteType_submodule_restrictTo_eq_of_qcqs` | qcqs scheme |
| EGA | I 9.4.7 | `exists_isFiniteType_submodule_restrictTo_eq_of_qcqs` | (b) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineExtend/Induction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
