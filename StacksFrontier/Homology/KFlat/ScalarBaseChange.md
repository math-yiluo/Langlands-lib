# K-flatness preserved by extending scalars

Module `StacksFrontier.Homology.KFlat.ScalarBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism of commutative rings, `kFlat_extendScalars` says that degreewise extension of scalars preserves K-flatness. Given an acyclic complex over the target ring, restriction of scalars remains acyclic. The projection formula identifies, after restriction, its total tensor with the extended complex with the source-ring total tensor against the original K-flat complex. This is acyclic by the K-flat hypothesis, and restriction also reflects acyclicity.

The file builds the projection formula for complexes (`baseChange_tensor_iso`, natural in the complex over the source ring by `baseChange_tensor_iso_naturality`) from its module-level natural isomorphism `projectionFormulaIso` and verifies compatibility with the total differential and the signed summand inclusions, with independent universes for the two rings and a module universe above both.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Y1](https://stacks.math.columbia.edu/tag/06Y1) | `kFlat_extendScalars` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.10 | `ι_tensorObj_d` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/ScalarBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso_hom_tmul`, `CochainComplex.KFlat.ScalarBaseChange.quasiIso_restrictScalars_iff`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.ScalarBaseChange.acyclic_restrictScalars_iff` is `CochainComplex.StacksKFlat.ScalarBaseChange.acyclic_restrictScalars_iff` here; `CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_iso` is `CochainComplex.StacksKFlat.ScalarBaseChange.baseChange_tensor_iso` here; `CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_isoX` is `CochainComplex.StacksKFlat.ScalarBaseChange.baseChange_tensor_isoX` here; `CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_isoX_hom_ι` is `CochainComplex.StacksKFlat.ScalarBaseChange.baseChange_tensor_isoX_hom_ι` here; `CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_isoX_inv_ι` is `CochainComplex.StacksKFlat.ScalarBaseChange.baseChange_tensor_isoX_inv_ι` here; `CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_iso_comm` is `CochainComplex.StacksKFlat.ScalarBaseChange.baseChange_tensor_iso_comm` here; `CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_iso_naturality` is `CochainComplex.StacksKFlat.ScalarBaseChange.baseChange_tensor_iso_naturality` here; `CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars` is `CochainComplex.StacksKFlat.ScalarBaseChange.kFlat_extendScalars` here; `CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso` is `CochainComplex.StacksKFlat.ScalarBaseChange.projectionFormulaIso` here; `CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso_natural_left` is `CochainComplex.StacksKFlat.ScalarBaseChange.projectionFormulaIso_natural_left` here; `CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso_natural_right` is `CochainComplex.StacksKFlat.ScalarBaseChange.projectionFormulaIso_natural_right` here; `CochainComplex.KFlat.ScalarBaseChange.ι_tensorObj_d` is `CochainComplex.StacksKFlat.ScalarBaseChange.ι_tensorObj_d` here; `CochainComplex.KFlat.ScalarBaseChange.ι_tleftCochain_map` is `CochainComplex.StacksKFlat.ScalarBaseChange.ι_tleftCochain_map` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
