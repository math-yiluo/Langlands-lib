# Composition of syntomic morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Comp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Syntomicity is preserved by composition of scheme morphisms.

`AlgebraicGeometry.syntomic_isStableUnderComposition` provides this as an instance for the morphism property `Syntomic`. Given syntomic `f : X ⟶ Y` and `g : Y ⟶ Z`, the proof chooses affine neighborhoods witnessing syntomicity of g at f(x). It takes an affine neighborhood of x over the chosen open of Y and uses the all-affine-pairs criterion for f. The section algebras form a tower, to which `Algebra.Syntomic.comp` applies.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01UH](https://stacks.math.columbia.edu/tag/01UH) | `syntomic_isStableUnderComposition` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/Comp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
