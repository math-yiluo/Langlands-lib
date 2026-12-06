# Shifts of the internal Hom of DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be DG algebras over a commutative ring R, in the same universe as the modules. Let N, P be right DG B-modules, with N carrying a compatible left DG A-action (`BimoduleStructure`). `DifferentialGradedModule.HomModuleData` presents the internal Hom as a right DG A-module whose degree-n piece is identified R-linearly with Homⁿ_B(N, P), compatibly with the differential and right A-action. It is realized, by private declarations of the file, by the direct sum of those homogeneous map modules, with (f·a)(x) = f(ax) and d(f) = d_P f − (−1)ⁿ f d_N for f of degree n. Associativity of the left action gives the right action law, and substituting the Leibniz rule on N into the commutator gives the Leibniz rule for this action.

`DifferentialGradedModule.shiftHomModuleIso` supplies presentations for both targets and an isomorphism Hom^•_B(N, P)[k] ≅ Hom^•_B(N, P[k]). On homogeneous maps it preserves the underlying values with no sign: degree n+k into P is degree n into P[k], and the factor (−1)ᵏ from the shift agrees with the change in the commutator differential. The theorem is existential in the two presentations; it does not fix arbitrary supplied presentations as its input.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQR](https://stacks.math.columbia.edu/tag/0FQR) | `shiftHomModuleIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
