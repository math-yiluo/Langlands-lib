# Finiteness is Zariski local on the target

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Finite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isZariskiLocalAtTarget_isFinite` proves target locality of finite morphisms. A morphism is finite if it is affine with a finite ring map on sections over each affine target open. The finite-ring-map property respects isomorphisms, is preserved by localization, and can be checked on localizations at elements generating the unit ideal. These give the affine-target description (the private lemma `hasAffineProperty_isFinite`), from which target locality follows.

The descent of finiteness from the limit of a cofiltered system to a stage, announced in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 6.3.10 | `isZariskiLocalAtTarget_isFinite` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Finite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_finite_app_of_isColimit`, `AlgebraicGeometry.exists_finite_app_of_maps`, `AlgebraicGeometry.exists_isFinite_affine_baseChange`, `AlgebraicGeometry.exists_isFinite_baseChange_of_isLimit`, `AlgebraicGeometry.exists_isFinite_of_isAffineHom`, `AlgebraicGeometry.finiteType_appTop_baseChangeMap`, `AlgebraicGeometry.isDirectedColimit_of_maps`, `AlgebraicGeometry.isFinite_iff_finite_appTop`, `AlgebraicGeometry.isFinite_of_baseChange_cover`, `AlgebraicGeometry.isFinite_of_finite_appTop`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
