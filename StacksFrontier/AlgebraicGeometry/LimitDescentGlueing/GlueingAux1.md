# Quasi-separatedness on a two-open cover

Module `StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.GlueingAux1`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a scheme is covered by quasi-separated opens A and B with quasi-compact intersection, `AlgebraicGeometry.quasiSeparatedSpace_of_sup` gives quasi-separatedness. Use the basis of affine opens contained in one of A or B. For a pair in the same member of the cover, compactness of the intersection follows from quasi-separatedness there. For a pair in different members, first intersect the affine open in B with the quasi-compact overlap, then take the intersection inside A; the two quasi-separatedness hypotheses give compactness in succession.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/GlueingAux1.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
