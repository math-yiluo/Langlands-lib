# Dimension functions and locally Noetherian spaces

Module `StacksFrontier.Topology.Dimension.DimensionFunctionCatenary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds three definitions in the namespace `TopologicalSpace`, for a topological space X.

- `IsLocallyNoetherianSpace X`: every point has an open neighbourhood U that is a `NoetherianSpace` in the subspace topology.
- `IsImmediateSpecialization x y`: x ⤳ y (that is, y lies in the closure of {x}), x ≠ y, and every z with x ⤳ z and z ⤳ y equals x or y.
- `DimensionFunction X`: a structure bundling δ : X → ℤ (the field `toFun`) with `strictAnti_specializes`, δ y < δ x for every specialization x ⤳ y with x ≠ y, and `step_immediate`, δ x = δ y + 1 for every immediate specialization x ⤳ y. A `CoeFun` instance lets one write δ x.

The file proves nothing about these notions. Its module docstring announces chains of irreducible closed subsets, catenarity, codimension and the existence of a dimension function on a neighbourhood of every point of a locally Noetherian sober catenary space (Tag 02IC); none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.2.1 | `IsLocallyNoetherianSpace` |  |
| SGA | 4 VI 2.15 | `IsLocallyNoetherianSpace` |  |
| SGA | 6 X 1.6 | `DimensionFunction` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/DimensionFunctionCatenary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 9 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
