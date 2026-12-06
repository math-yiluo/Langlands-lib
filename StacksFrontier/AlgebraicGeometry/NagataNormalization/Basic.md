# Finite normalization over a Nagata base

Module `StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For quasi-compact, quasi-separated `f : X → S`, `isFinite_fromNormalization_of_module_finite` gives finiteness of the relative normalization over S if, on each affine open `U ⊆ S`, the integral closure of `Γ(U, 𝒪_S)` in `Γ(f⁻¹U, 𝒪_X)` is finite as a module.

The theorem `isFinite_fromNormalization` verifies this criterion for S Nagata and X reduced, with f quasi-compact and quasi-separated, finitely many irreducible components on each quasi-compact open of X, and finitely generated residue-field extensions at the generic points of X. Evaluation injects the affine normalization ring into a finite product of integral closures in the corresponding residue fields. The factors are finite by the Nagata condition, and the base ring is Noetherian. For f quasi-compact and locally of finite type with X reduced and S Nagata, `isFinite_fromNormalization_of_locallyOfFiniteType` supplies the remaining hypotheses: X is locally Noetherian, and the residue field extensions are essentially of finite type. The specialization `Scheme.isFinite_normalization` treats the normalization obtained from the generic-point residue fields of a Nagata scheme, retaining the finite-components hypothesis on quasi-compact opens; its source is reduced and surjective on stalks, which gives the residue-field condition.

`IsNagataScheme` is not a class and enters each statement as an explicit hypothesis. The module docstring and the docstring of `Scheme.isFinite_normalization` refer to a form of the last result without the finite-components hypothesis, and the module docstring also announces results over a field; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AVK](https://stacks.math.columbia.edu/tag/0AVK) | `isFinite_fromNormalization` |  |
| [03GR](https://stacks.math.columbia.edu/tag/03GR) | `isFinite_fromNormalization_of_locallyOfFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NagataNormalization/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.isFinite_normalization_of_isNagataScheme`, `AlgebraicGeometry.isDominant_normalizationOverField`, `AlgebraicGeometry.isFinite_normalizationOverField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
