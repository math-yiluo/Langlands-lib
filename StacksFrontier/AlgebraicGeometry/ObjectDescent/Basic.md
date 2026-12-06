# Descending a finitely presented scheme to a stage

Module `StacksFrontier.AlgebraicGeometry.ObjectDescent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `D : I ⥤ Scheme` be a cofiltered diagram of quasi-compact quasi-separated schemes with affine transition maps, `I` essentially small in the scheme universe, and `c` a limit cone with vertex `S = lim D`. `exists_model_of_finitePresentation` (namespace `AlgebraicGeometry.LimitFPObjectDescent`) shows that a finitely presented `S`-scheme `X` is isomorphic over `S` to the pullback along `S ⟶ D i` of a finitely presented `D i`-scheme, for some `i`.

The construction approximates the arrow `X ⟶ S` by a cofiltered system of arrows between schemes of finite type over the terminal scheme `Spec ℤ`; such arrows are finitely presented (`finitePresentation_of_finiteType_over_terminal`). `arrowConeProjectionsIsLimit` identifies the source and target limit cones of a limiting arrow cone. `pullbackArrowDiagram` then regards each arrow as an object over the limiting target by base change, and `pullbackArrowConeIsLimit` proves that the resulting cone over that target is limiting by the source universal property. Finite presentation factors the identity through a stage of this system, giving a retraction (`exists_retract_pullbackArrowDiagram`). Factor the needed base map through a stage of the given `D`, and descend the retraction using `exists_model_of_retract_of_finiteType`. The result is existence of a model, not a separate assertion about descent of all maps between models.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZM](https://stacks.math.columbia.edu/tag/01ZM) | `exists_model_of_finitePresentation` | part (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 10.8 | `finitePresentation_of_finiteType_over_terminal` | special case |
| SGA | 3 VIB 10.0 | `exists_model_of_finitePresentation` | (ii) |
| SGA | 4 VII 5.2 | `exists_model_of_finitePresentation` | (b) |
| SGA | 4 VII 5.3 | `exists_model_of_finitePresentation` | essential surjectivity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ObjectDescent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
