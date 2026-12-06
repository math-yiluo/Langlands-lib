# Discreteness of a scheme finite over a field

Module `StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `p : Y → Spec k` is finite and k is a field, then Y has discrete underlying topology (`AlgebraicGeometry.discreteTopology_of_isFinite_over_field`). A finite morphism has discrete point fibres, and the fibre over the unique point of `Spec k` is all of Y. Neither étaleness nor an algebraically closed field is assumed. The results on base change to an algebraic closure and on étale fundamental groups announced in the module docstring are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 6.1.7 | `discreteTopology_of_isFinite_over_field` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FundamentalGroup/AlgebraicClosureBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
