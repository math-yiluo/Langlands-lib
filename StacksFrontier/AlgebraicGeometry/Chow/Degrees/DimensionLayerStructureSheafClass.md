# Strict decrease of relative dimension under specialization

Module `StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerStructureSheafClass`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X → S` be locally of finite type over the base of a `ChowSituation`. If `y ∈ closure({x})` and `y ≠ x`, `relativeDimension_lt_of_mem_closure_of_ne` gives `d(y) < d(x)` for the relative dimension attached to the base dimension function. The relative-dimension formula under universal catenarity identifies it with a dimension function on X, whose strict specialization law applies. The drop need not be exactly one unless the specialization is immediate.

This is the only result of the file. The module docstring describes Tag 02S9, the comparison of cycles with the Grothendieck group of a dimension layer, and the definitions and results leading to it; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/Degrees/DimensionLayerStructureSheafClass.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 1 are kept. The 53 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
