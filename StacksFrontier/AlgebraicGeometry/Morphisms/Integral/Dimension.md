# Dimension inequality under an integral morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`topologicalKrullDim_le_of_isIntegralHom`: the topological Krull dimension of the source of an integral morphism f : X ⟶ Y is at most that of its target. The dimension of X is the supremum of its local dimensions, and the local dimension at x is bounded by the dimension of f⁻¹(U) for an affine open U containing f(x). Over each affine target open the inverse image is affine, and the section-ring homomorphism is integral. Apply the inequality for an integral ring extension and read the dimensions of the affine opens as dimensions of the corresponding spectra. The equality for surjective integral morphisms that the module docstring announces is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0ECG](https://stacks.math.columbia.edu/tag/0ECG) | `topologicalKrullDim_le_of_isIntegralHom` | dimension inequality |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.1.5 | `topologicalKrullDim_le_of_isIntegralHom` | dim(B) ≤ dim(A) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Integral/Dimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.topologicalKrullDim_eq_of_isIntegralHom_of_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
