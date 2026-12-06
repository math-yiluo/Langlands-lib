# Multiplication isomorphisms of iterated nonnegative tensor powers

Module `StacksFrontier.AlgebraicGeometry.TensorPowerAssoc.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object L of a monoidal category, `powAddIso` defines `L^(⊗n) ⊗ L^(⊗m) ≃ L^(⊗(n + m))` using the right unitor for `m = 0` and inverse associativity followed by right tensoring the previous comparison in the successor case. `powAddIso_hom` identifies its forward map with `powAdd` by the same recursion. `powAddIso_zero_right` gives the right unit normalization.

Since the first iterated power is `1 ⊗ L`, `powAdd_one_right` and `powAddIso_one_right` identify multiplication with that factor with the left unitor whiskered by `L^(⊗n)`. The monoidal triangle identity gives this from the base and successor formulas. These definitions and normalizations do not assume a braiding. The module docstring also announces the associativity constraint, the left unit and commutativity constraints in isomorphism form, and a transport isomorphism along equal exponents, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 VI 1.3.4 | `powAddIso` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowerAssoc/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 6 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
