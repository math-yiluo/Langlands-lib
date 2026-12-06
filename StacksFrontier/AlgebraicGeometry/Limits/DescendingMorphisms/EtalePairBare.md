# Finite presentation of a base-changed morphism

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtalePairBare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S finitely presented and any g : T → S, `AlgebraicGeometry.finitePresentation_pullback_snd` proves that X ×_S T → T is finitely presented. The three components, local finite presentation, quasi-compactness, and quasi-separatedness, are preserved by base change. There is no étaleness or limit hypothesis; the descent of étale pairs over a cofiltered limit announced in the module docstring is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.6.2 | `finitePresentation_pullback_snd` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/EtalePairBare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 1 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
