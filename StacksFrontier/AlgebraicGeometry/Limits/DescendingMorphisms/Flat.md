# Flat morphisms descend to a stage

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a locally finitely presented morphism over one stage of an essentially small cofiltered system of schemes with affine transition maps and a chosen limit. Assume the stage base, source and target are quasi-compact and quasi-separated. If the morphism becomes flat after base change to the limit, `exists_flat_baseChange_of_limitBaseChange` gives a later stage where it is flat (Tag 04AI).

The proof first uses the corresponding algebraic descent for a finitely presented ring map over a filtered colimit. On affine charts, the ring map on global sections detects flatness and gives a later stage. Finitely many chart conditions are moved to a common stage, where flatness is local. The reformulation for the base-changed structure morphism, announced in the module docstring, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04AI](https://stacks.math.columbia.edu/tag/04AI) | `exists_flat_baseChange_of_limitBaseChange` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 21.15.9 | `locallyOfFinitePresentation_baseChangeMap` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.flat_overPullback_terminal_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
