# Finite-type ideal sheaves cutting out closed complements

Module `StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.QuasiCompactOpenIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of module sheaves into the structure sheaf, `idealOfHom` is the image ideal on an open. If the source is quasi-coherent, these ideals commute with localization on affine standard opens and define `idealSheafDataOfHom`. If the source is also of finite type, the resulting ideal sheaf is of finite type.

On a quasi-compact quasi-separated scheme, suppose an ideal sheaf is the unit ideal on a quasi-compact open. The theorem `Scheme.IdealSheafData.exists_isFiniteType_le_forall_ideal_eq_top` finds a finite-type ideal subsheaf still equal to the unit ideal there, by extending a finite-type subobject of the restriction. Applied to the vanishing ideal of the closed complement, it gives `exists_isFiniteType_idealSheafData_support_eq_compl`: the complement is the vanishing locus of a finite-type quasi-coherent ideal sheaf, not necessarily its own radical ideal sheaf.

The module docstring also lists the factorization of a morphism to the structure sheaf through its image ideal sheaf, and that this factorization is an epimorphism; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PH](https://stacks.math.columbia.edu/tag/01PH) | `exists_isFiniteType_idealSheafData_support_eq_compl` | (2) ⟹ (4) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/ExtendFiniteType/QuasiCompactOpenIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 13 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.epi_toIdealPowOfHom`, `AlgebraicGeometry.mem_idealOfHom_iff`, `AlgebraicGeometry.toIdealPowOfHom`, `AlgebraicGeometry.toIdealPowOfHom_ι`, `AlgebraicGeometry.toIdealPowOfHom_ι_assoc`, `AlgebraicGeometry.val_toIdealPowOfHom_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
