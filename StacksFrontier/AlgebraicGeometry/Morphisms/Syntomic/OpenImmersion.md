# Syntomicity of open immersions

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.OpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Every open immersion of schemes is syntomic.

`AlgebraicGeometry.syntomic_of_isOpenImmersion` takes a morphism `f` with `IsOpenImmersion f` and gives `Syntomic f`. The proof uses the general open-immersion criterion for affine-local ring properties containing identities, applied to `RingHom.Syntomic`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01UJ](https://stacks.math.columbia.edu/tag/01UJ) | `syntomic_of_isOpenImmersion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/OpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
