# Finite presentation of a base-changed structural morphism

Module `StacksFrontier.AlgebraicGeometry.GenericFlatness.ImageBaseChangeGeneric`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`finitePresentation_pullback`: for a morphism g : T → S and a scheme X over S whose structure morphism is of finite presentation, the base change X ×_S T → T is again of finite presentation. Finite presentation is local finite presentation together with quasi-compactness and quasi-separatedness, and each of the three is stable under base change.

The generic compatibility of scheme-theoretic images with base change announced in the module docstring, and the steps of its proof, are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 III 0.13 | `finitePresentation_pullback` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GenericFlatness/ImageBaseChangeGeneric.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.GenericFlatness.appTop_fst_apply_eq_appTop_snd_apply`, `Stacks.GenericFlatness.exists_affine_source_cover`, `Stacks.GenericFlatness.exists_good_open_of_isAffine`, `Stacks.GenericFlatness.exists_good_open_of_isAffine_target`, `Stacks.GenericFlatness.exists_good_open_of_isIntegral`, `Stacks.GenericFlatness.exists_good_open_of_isReduced`, `Stacks.GenericFlatness.exists_nonempty_integral_affine_open`, `Stacks.GenericFlatness.exists_nonempty_open_forall_of_finite`, `Stacks.GenericFlatness.isLocalizedModule_appTop_pullback_basicOpen`, `Stacks.GenericFlatness.overPullbackOpenCover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
