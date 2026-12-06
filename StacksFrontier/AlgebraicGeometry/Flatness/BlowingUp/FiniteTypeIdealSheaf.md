# Finite type ideals and finite presentation of a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.Flatness.BlowingUp.FiniteTypeIdealSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemmas `Scheme.IdealSheafData.IsFiniteType.mul` and `Scheme.IdealSheafData.IsFiniteType.sup` show that products and sums preserve finite type by finite generation on each affine open. `AlgebraicGeometry.finitePresentation_subschemeι_iff_isFiniteType` equates finite presentation of the closed immersion associated to an ideal sheaf I with finite generation of I on every affine open. The two directions use the characterization of finitely presented surjections by finitely generated kernels and the fact that a closed immersion is quasi-compact and quasi-separated. `AlgebraicGeometry.finitePresentation_comap_subschemeι` preserves finite presentation after taking the scheme-theoretic inverse image along any morphism, by identifying the new immersion as a base change.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.6.1 | `finitePresentation_subschemeι_iff_isFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/BlowingUp/FiniteTypeIdealSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
