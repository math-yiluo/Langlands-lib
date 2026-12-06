# Relative very ampleness and quasi-projectivity of projective morphisms

Module `StacksFrontier.AlgebraicGeometry.ProjectiveBundleProperFiniteType.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be projective in the sense of `StacksIsProjective`. Then `StacksIsProjective.exists_isRelativelyVeryAmple` provides an invertible module on `X` very ample relative to `f`. The closed immersion into the projective bundle of a quasi-coherent finite type module also qualifies as an immersion in the definition of relative very ampleness; pull back the degree-one twist along this immersion.

`StacksIsProjective.isQuasiProjective` combines the very ample module with properness of `f`, which supplies local finite type and quasi-compactness. Quasi-compactness allows relative very ampleness to imply relative ampleness. This is Tag 07RL and the projective case in Tag 0B43, without requiring an ample invertible sheaf on the base. The properness result is used as an input from the imported theory, rather than established for the bundle projection in this file.

The module docstring also announces properness of the projective bundle of a quasi-coherent module of finite type (in both presentations) the finite spanning of its sections over affine opens, and properness of (locally) projective morphisms (Tag 01WC); these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07RL](https://stacks.math.columbia.edu/tag/07RL) | `StacksIsProjective.isQuasiProjective` |  |
| [0B43](https://stacks.math.columbia.edu/tag/0B43) | `StacksIsProjective.isQuasiProjective` | part (5), a projective morphism is in `QP_S`; the source's hypothesis that `S` has an ample invertible sheaf is not needed, Tag 07RL needing no such hypothesis |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveBundleProperFiniteType/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.exists_finset_span_of_isFiniteType`, `AlgebraicGeometry.isProper_schemeProjectiveBundleToBase`, `Stacks.RelativeProj.isProper_projectiveBundleToBase_of_isFiniteType`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsProjective.exists_isRelativelyVeryAmple` is `AlgebraicGeometry.StacksIsProjective.exists_isRelativelyVeryAmple` here; `AlgebraicGeometry.IsProjective.isQuasiProjective` is `AlgebraicGeometry.StacksIsProjective.isQuasiProjective` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
