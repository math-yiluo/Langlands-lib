# The degree-zero structure map of a sheaf graded algebra

Module `StacksFrontier.AlgebraicGeometry.ProjBundleSurjection.Chart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf graded algebra `A` on `S` and an open `U`, `strZeroSheaf A U` maps `Γ(S,U)` to the degree-zero part of the graded section ring. The definition composes the structure map with projection to degree zero. Because the structure map already lands in that degree, `coe_strZeroSheaf_apply` shows that the projected value, viewed in the full section ring, equals the original value. No affineness assumption on `U` is needed.

The module docstring announces the morphism of charts induced by a graded surjection, its closed-immersion and glueing properties, and a composition law for induced morphisms of `Proj`; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjBundleSurjection/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 2 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
