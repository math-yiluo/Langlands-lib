# A syntomic subscheme of a smooth scheme is regularly immersed

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.SyntomicIntoSmooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an immersion i : Y → X and a smooth morphism f : X → S with i ≫ f syntomic, `isRegularImmersion_of_syntomic_of_smooth` proves that i is a regular immersion. Factor i as a closed immersion j into an open of X (its coborder). On affine charts, smoothness makes the fibre local rings of the ambient scheme regular and syntomicity makes the fibre quotients complete intersections, so the fibre ideals admit regular generators; finite presentation on both sides makes the defining ideal finitely generated; and the fibrewise gluing criterion for j makes the defining ideal sheaf regular. `appLE_comp_app`: for j : Z → Y and g : Y → S, the map on sections of j ≫ g over W is that of g followed by `j.app U`. `isRegularImmersion_of_smooth_of_smooth` is the case of a smooth composite, which is syntomic.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067T](https://stacks.math.columbia.edu/tag/067T) | `isRegularImmersion_of_syntomic_of_smooth` |  |
| [067U](https://stacks.math.columbia.edu/tag/067U) | `isRegularImmersion_of_smooth_of_smooth` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VII 1.10 | `isRegularImmersion_of_syntomic_of_smooth` | more general |
| SGA | 6 VII 1.10 | `isRegularImmersion_of_smooth_of_smooth` |  |
| SGA | 1 II 4.16 | `isRegularImmersion_of_smooth_of_smooth` | X smooth ⇒ i regular |
| SGA | 6 VIII 1.1 | `isRegularImmersion_of_smooth_of_smooth` | more general |
| SGA | 6 VIII 1.3 | `isRegularImmersion_of_smooth_of_smooth` | more general |
| SGA | 6 VIII 1.8 | `isRegularImmersion_of_smooth_of_smooth` | partial, special case |
| SGA | 6 VIII 2.4 | `isRegularImmersion_of_smooth_of_smooth` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/SyntomicIntoSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
