# Relative finite presentation over a locally finitely presented morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.RelativeFinitePresentation.FinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be locally of finite presentation and let M be a quasi-coherent module sheaf on X. `isFinitelyPresentedRelative_iff_isFinitePresentation` proves that M is finitely presented relative to f if and only if M is finitely presented as a sheaf of modules on X (Tag 09T8).

The map of section rings on any compatible affine pair is finitely presented as an algebra map. This makes relative finite presentation of the module of sections equivalent to ordinary module finite presentation over the source chart ring. The sheaf side is checked using the affine module equivalence on each source chart. Finite presentation of the affine section modules supplies local finite presentations of the restricted sheaf, which glue; in the reverse direction a sheaf presentation gives finite presentation of sections on each affine open.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09T8](https://stacks.math.columbia.edu/tag/09T8) | `isFinitelyPresentedRelative_iff_isFinitePresentation` | relative_iff_finite_presentation |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/RelativeFinitePresentation/FinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
