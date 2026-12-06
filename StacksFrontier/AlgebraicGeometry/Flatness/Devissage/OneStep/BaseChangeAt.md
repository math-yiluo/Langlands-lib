# Base change of one-step dévissage at a point

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.OneStep.BaseChangeAt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be locally of finite type, F quasi-coherent of finite type, and D a one-step dévissage at x ∈ X. Let h : S' → S have affine source and carry s' to f(x) with an isomorphism on residue fields there. Given base-change data B of the underlying dévissage along h and points x', z', y' of the base-changed schemes lying over x, z, y and over s', `OneStepDevissageAt.exists_baseChange` gives a one-step dévissage at x' of X ×_S S' → S' with the pulled-back module. It identifies its underlying dévissage with that of B and its two distinguished auxiliary points with z' and y' (by heterogeneous equalities).

The residue-field isomorphism identifies the original and new distinguished fibres, carrying the support condition and its dimension. Uniqueness of points with the prescribed projections gives the required point equalities and singleton fibre over y'; the corresponding residue-field comparison transports pure transcendence. This theorem upgrades supplied base-change data and lifted points, rather than constructing them from h alone.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05H8](https://stacks.math.columbia.edu/tag/05H8) | `exists_baseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep/BaseChangeAt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
