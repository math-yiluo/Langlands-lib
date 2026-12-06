# Separatedness of relative Proj

Module `StacksFrontier.AlgebraicGeometry.BlowUpSeparatedInput.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the relative `Proj` of the quasi-coherent, nonnegatively graded algebra of a `Stacks.RelativeProj.Situation`, the structure morphism to the base is separated: `isSeparated_relativeProjToBase` (Tag 01O2).

Over an affine open `U` of the base, the chart structure morphism `Proj Γ(U, 𝒜) ⟶ U` is separated (`isSeparated_projInclusionToOpen`): it is the morphism of `Proj` to the spectrum of its degree-zero ring, followed by a morphism of affine schemes and an isomorphism. The restriction of the relative `Proj` to `U` and the chart are pullbacks of the same cospan, hence isomorphic as arrows, and separatedness is local at the target.

The module docstring also announces separatedness of the blowup morphism and a reduction of Tag 0806; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01O2](https://stacks.math.columbia.edu/tag/01O2) | `_root_.Stacks.RelativeProj.Situation.isSeparated_relativeProjToBase` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.14.1 | `isSeparated_projInclusionToOpen` | special case |
| EGA | II 3.1.3 | `_root_.Stacks.RelativeProj.Situation.isSeparated_relativeProjToBase` | separated over Y |
| EGA | II 8.14.1 | `_root_.Stacks.RelativeProj.Situation.isSeparated_relativeProjToBase` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/BlowUpSeparatedInput/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.BlowUpSeparatedInput.isSeparated_blowUpToBase`, `Stacks.AlgebraicGeometry.BlowUpSeparatedInput.nonempty_isTerminal_blowUp_of'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
