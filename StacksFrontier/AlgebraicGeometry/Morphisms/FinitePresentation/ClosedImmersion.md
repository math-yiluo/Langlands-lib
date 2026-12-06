# Finite presentation of a closed immersion and its ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.ClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion i : Z → X, `finitePresentation_iff_isFiniteType_idealSheaf` identifies finite presentation of i with finite type of its defining ideal sheaf on X.

The proof identifies the sections of the ideal sheaf with the kernel of the induced ring map on sections. The ideal sheaf is quasi-coherent, so being of finite type can be checked by finite generation of those modules on affine opens. For a closed immersion the affine maps on sections are surjective, and their finite presentation is equivalent to finite generation of their kernels. Quasi-compactness and quasi-separatedness are automatic for a closed immersion, giving the stated finite-presentation conclusion.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.4.5 | `finitePresentation_iff_isFiniteType_idealSheaf` | closed immersion case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/ClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
