# Clearing denominators on a basic open

Module `StacksFrontier.AlgebraicGeometry.ModuleSectionExtension.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For F quasi-coherent, V affine and f a section of the structure sheaf over V, restriction of sections to the basic open D(f) is localization away from f (`isLocalizedModule_restrictₗ` of the imported file). The theorem `exists_pow_smul_eq_res` says that multiplying a section on D(f) by some power of the restriction of f makes it the restriction of a section on V. `exists_pow_smul_eq_zero` says that a section over V vanishing on D(f) is killed by a power of f, and `exists_pow_smul_eq_of_res_eq` that two sections over V agreeing on D(f) agree after multiplication by a power of f. Each is one property of `IsLocalizedModule`; `res` and `resR` abbreviate restriction of sections of a module and of the structure sheaf.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.4.1 | `exists_pow_smul_eq_res` | partial |
| EGA | I 1.4.1 | `exists_pow_smul_eq_zero` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleSectionExtension/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
