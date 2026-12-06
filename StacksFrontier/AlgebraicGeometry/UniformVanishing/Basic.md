# Finite affine open covers of quasi-compact schemes

Module `StacksFrontier.AlgebraicGeometry.UniformVanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact scheme T, `exists_fin_affineOpen_cover` gives m ∈ ℕ and affine opens B j, j ∈ `Fin m`, with union T. It takes a finite subcover from the affine-open basis by compactness of the whole open and reindexes that cover by its cardinality. No quasi-separatedness is needed.

The module docstring announces the uniform vanishing of higher direct images of Tag 01XJ and the induction proving it; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/UniformVanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
