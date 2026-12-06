# Properness is fpqc local on the target

Module `StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`stacks_isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact` shows that separatedness descends along surjective flat quasi-compact morphisms: separatedness is the diagonal of being a closed immersion, and closed immersions descend. `stacks_isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact` combines this with descent of universal closedness and local finite type. With stability of properness under flat base change, the library's criterion `Stacks.Descent.isLocalAtTarget_fpqcPrecoverage` (Tag 02KP) gives the instance `isProper_isLocalAtTarget_fpqc`: properness is local on the target for Mathlib's fpqc precoverage on schemes.

The module docstring also announces fpqc locality of separatedness and of universal closedness as instances; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02L1](https://stacks.math.columbia.edu/tag/02L1) | `isProper_isLocalAtTarget_fpqc` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.7.1 | `stacks_isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact` | (i) |
| SGA | 1 VIII 4.8 | `stacks_isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact` | partial |
| SGA | 4 IV 8.5.5 | `stacks_isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact` | partial |
| EGA | IV 2.7.1 | `stacks_isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact` | (vii) |
| SGA | 1 VIII 4.8 | `stacks_isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact` | partial |
| SGA | 4 IV 8.5.5 | `stacks_isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact` | Target |
| EGA | IV 2.7.1 | `isProper_isLocalAtTarget_fpqc` | more general |
| SGA | 1 VIII 4.8 | `isProper_isLocalAtTarget_fpqc` | more general |
| SGA | 4 IV 8.5.5 | `isProper_isLocalAtTarget_fpqc` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/ProperFpqcLocalAtTarget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isSeparated_isLocalAtTarget_fpqc`, `AlgebraicGeometry.universallyClosed_isLocalAtTarget_fpqc`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact` is `AlgebraicGeometry.stacks_isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact` here; `AlgebraicGeometry.isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact` is `AlgebraicGeometry.stacks_isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
