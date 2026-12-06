# An affine-open criterion for relative finite presentation

Module `StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.RelativeFinitePresentation.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X → S locally of finite type and a quasi-coherent module sheaf M on X, `isFinitelyPresentedRelative_iff_affine` identifies finite presentation relative to f with the following test (Tag 09T7): for every affine U in X and affine V in S with U contained in f⁻¹(V), the section module Γ(M,U) is finitely presented relative to Γ(S,V) through Γ(X,U). The algebra structure is induced by the section map of f.

The proof refines the cover in the definition by principal opens on source and base. On those opens quasi-coherence turns restriction into module localization, and the relative algebraic finite-presentation property survives the relevant localization and base change. Finite families of basic opens generating the unit ideal let the proof pass back to any compatible pair of affine opens. The other direction chooses affine covers and applies the test on their charts.

The module comment also announces a restriction theorem; the result here is the affine-open characterization.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09T7](https://stacks.math.columbia.edu/tag/09T7) | `isFinitelyPresentedRelative_iff_affine` | affine-open characterization |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/RelativeFinitePresentation/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFinitelyPresentedRelative_resLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
