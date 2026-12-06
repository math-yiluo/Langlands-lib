# Strict transforms of modules and schemes

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransform`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ S` and an ideal sheaf on `S`, `blowUpPullback` is the base change of the blowup along `f`. Its two projections map to `X` and to the blowup. `exceptionalPullbackSet` is the inverse image of the support of the exceptional ideal under the latter projection.

`strictTransformSheaf` takes the pullback of a module on `X` and quotients it by the subsheaf of sections supported on that exceptional inverse image. `strictTransformIdeal` is the ideal sheaf that `Scheme.IdealSheafData.ofIdeals` assembles from the supported sections of the structure sheaf of the base change over each affine open. `strictTransform` is the closed subscheme cut out by this ideal, with inclusion `strictTransformι`. These constructions carry Tag 080D. The results the module docstring lists (closedness of the exceptional inverse image, its description as a preimage of the support, and the comparison of the ideal with the kernel and with the supported sections) are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080D](https://stacks.math.columbia.edu/tag/080D) | `strictTransformSheaf` | strict transform of a module |
| [080D](https://stacks.math.columbia.edu/tag/080D) | `strictTransformIdeal` | ideal of the strict transform of a scheme |
| [080D](https://stacks.math.columbia.edu/tag/080D) | `strictTransform` | strict transform of a scheme |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 8 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.supportedSectionsSubmodule_unit_eq_ker`, `Stacks.Blowup.coe_exceptionalPullbackCompl`, `Stacks.Blowup.exceptionalPullbackCompl`, `Stacks.Blowup.exceptionalPullbackSet_eq_preimage_support`, `Stacks.Blowup.ideal_strictTransformIdeal_le`, `Stacks.Blowup.ideal_strictTransformIdeal_of_quasiCompact`, `Stacks.Blowup.instIsClosedImmersionStrictTransformι`, `Stacks.Blowup.isClosed_exceptionalPullbackSet`, `Stacks.Blowup.strictTransformIdeal_eq_ker`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
