# Replacing an immersion by a closed immersion into a finite-presentation scheme

Module `StacksFrontier.AlgebraicGeometry.FiniteTypeClosedInFinitePresentation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.FinitePresentation.comp` composes finite-presentation morphisms using composition of the three properties: local finite presentation, quasi-compactness and quasi-separatedness.

Suppose X is quasi-compact, S quasi-separated, and `X → S` factors through an immersion into a scheme of finite presentation over S. `AlgebraicGeometry.exists_qcqs_finitePresentation_isClosedImmersion_of_exists_immersion` replaces this with a closed immersion into a quasi-compact, quasi-separated scheme of finite presentation over S, over the same structure map. Factor the immersion as a closed immersion into the coborder open, then choose a quasi-compact open there containing its image. The open's inclusion into the original target is of finite presentation, as is the composite to S. `exists_finitePresentation_isClosedImmersion_of_exists_immersion` forgets the two properties of the new ambient scheme. The initial immersion is assumed, so neither theorem proves Tag 01ZG itself. The Tag 01TR statement for both notions of finite presentation, listed in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.6.4 | `FinitePresentation.comp` | (ii), special case |
| EGA | IV 1.4.3 | `FinitePresentation.comp` | (ii), special case |
| EGA | IV 1.6.2 | `FinitePresentation.comp` |  |
| SGA | 1 VIII 3.6 | `FinitePresentation.comp` |  |
| SGA | 6 III 1.14 | `AlgebraicGeometry.locallyOfFinitePresentation_comp` | special case |
| EGA | IV 1.4.3 | `AlgebraicGeometry.locallyOfFinitePresentation_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteTypeClosedInFinitePresentation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.locallyOfFinitePresentation_comp_and_finitePresentation_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
