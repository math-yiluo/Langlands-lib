# The entire open of a nonempty scheme is nonempty

Module `StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.Degree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonempty scheme X, the top open of X, viewed as a subspace, is nonempty; this is the instance `Stacks.Chow.nonempty_opens_top`, whose witness is any point of X, which lies in the top open. The module docstring announces that the degree ∑ₓ ordₓ(h)·[κ(x) : k] of the principal divisor of a nonzero rational function h on ℙ¹ over a field k vanishes (the projective-line case of Stacks 02RU), together with the two affine charts, their coordinates and the compactness of ℙ¹; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/Degree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 1 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
