# Flatness of a sheaf associated to a module

Module `StacksFrontier.AlgebraicGeometry.Modules.TildeFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and an R-module M, `isFlat_tilde_iff_flat` proves that the associated sheaf M̃ is flat on Spec R if and only if M is flat over R. The stalk of M̃ at a prime 𝔭, a module over the stalk of the structure sheaf, is flat exactly when M_𝔭 is flat over R_𝔭 (a private lemma, by invariance of flatness under localization of the base), so the stalkwise criterion `AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat` reduces the assertion to the local criterion `flat_iff_forall_flat_atPrime` for modules. There is no finite-generation hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05P0](https://stacks.math.columbia.edu/tag/05P0) | `isFlat_tilde_iff_flat` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.15.5 | `isFlat_tilde_iff_flat` | case A = B, φ = id |
| EGA | IV 2.1.2 | `isFlat_tilde_iff_flat` | A = B, φ = id |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/TildeFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
