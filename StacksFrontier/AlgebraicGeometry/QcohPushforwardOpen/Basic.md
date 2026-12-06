# Localization on a principal open and quasi-compact open inclusions

Module `StacksFrontier.AlgebraicGeometry.QcohPushforwardOpen.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module sheaf F on a scheme, a quasi-compact quasi-separated open W and a function g on W, restriction of sections to `V = D(g)` is localization of the section module away from g (`isLocalizedModule_restrictₗ_of_eq`). The lemma allows V to be given separately with an equality identifying it with the basic open. The module docstring also announces quasi-coherence of the direct image of a restriction to an open subscheme, which is not in the file.

On a locally Noetherian scheme, `quasiCompact_ι_of_isLocallyNoetherian` makes the inclusion of any open subscheme quasi-compact. The intersection with an affine open of the ambient scheme is quasi-compact because the affine open has Noetherian underlying space.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.6.2 | `isLocalizedModule_restrictₗ_of_eq` | Γ(D(f) |
| EGA | I 6.1.2 | `quasiCompact_ι_of_isLocallyNoetherian` | more general |
| EGA | I 6.6.4 | `quasiCompact_ι_of_isLocallyNoetherian` | (i), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohPushforwardOpen/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QcohPushforwardOpen.isQuasicoherent_pushforward_pullback_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
