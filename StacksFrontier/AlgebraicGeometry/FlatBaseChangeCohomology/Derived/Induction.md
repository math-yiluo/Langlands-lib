# Derived flat base change by affine-cover induction

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.Induction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`BaseChangeIsIso f`, for `f : X ⟶ S`, is the property that the canonical derived base-change map is invertible on every quasi-coherent module placed in degree zero, for all cartesian squares `IsPullback g' f' f g` with both g and g' flat. `baseChangeIsIso_of_isAffineHom` supplies it for affine morphisms. `baseChangeIsIso_of_cover_base` and `baseChangeIsIso_of_cover_source` give a base open-cover reduction and a two-open source reduction, the latter using Mayer–Vietoris and the comparison on the intersection.

Over an affine base, `baseChangeIsIso_of_isSeparated_of_cover` inducts on the size of a finite affine cover of the source; separatedness makes the intersections affine. `baseChangeIsIso_of_quasiSeparated_of_cover` then handles quasi-separated sources by the same induction: the intersection of a finite affine union and the last affine open is quasi-compact, and its structure morphism factors through the last affine open, so it is separated and the earlier case applies. The empty cover is handled by the empty scheme. `baseChangeIsIso_of_isAffine` handles quasi-compact quasi-separated morphisms over affine bases, and `baseChangeIsIso` gives the property for every quasi-compact quasi-separated morphism, combining these over the affine opens of the base. The quantified inputs are quasi-coherent modules, not arbitrary complexes with quasi-coherent cohomology.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/Induction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FlatBaseChangeDerived.BaseChangeIsIso.congr`, `Stacks.AlgebraicGeometry.FlatBaseChangeDerived.compactCover_preimage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
