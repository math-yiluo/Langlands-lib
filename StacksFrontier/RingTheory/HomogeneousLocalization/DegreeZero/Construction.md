# Scalar restriction for a localized graded module

Module `StacksFrontier.RingTheory.HomogeneousLocalization.DegreeZero.Construction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ℕ-graded R-algebra S and an S-module M with compatible R-action, `SLoc` is the homogeneous localization `S_(f)`, and `MLocAll` is the full localization `M_f` at powers of f. `instTowerRA0S` makes `R → S₀ → S` a scalar tower, since multiplication by a degree-zero element agrees with the restricted scalar action. `instModuleSLocMLocAll` gives `M_f` its `S_(f)`-module structure by restriction along `S_(f) → S_f`. These declarations do not require a degree or homogeneity witness for f, nor do they define the degree-zero submodule of `M_f`.

The module docstring announces finiteness results for `S_(f)` and `M_(f)`; the file does not contain them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.2.1 | `SLoc` |  |
| EGA | II 2.2.7 | `SLoc` | S_(f), special case |
| EGA | II 8.2.1 | `SLoc` | special case |
| SGA | 6 VI 2.3.2 | `SLoc` | special case |
| EGA | 0 1.2.3 | `MLocAll` |  |
| EGA | I 1.3.1 | `MLocAll` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/HomogeneousLocalization/DegreeZero/Construction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 4 are kept. The 9 left out are not needed by the results for which the extract is made: `MLoc`, `algMapRtoA0`, `algMapRtoA0_eq`, `deg0frac`, `deg0frac_mem_MLoc`, `gradeZero_finiteType`, `instVAddNatInt`, `mem_MLoc_iff`, `vadd_nat_int`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 10 others belong to declarations left out.
