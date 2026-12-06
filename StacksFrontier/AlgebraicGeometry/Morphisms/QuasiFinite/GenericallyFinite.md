# Finiteness near a generic fibre

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be locally of finite type and quasi-separated and let η be the generic point of an irreducible component of Y. In `AlgebraicGeometry.finite_preimage_singleton_iff_exists_affine_opens_isFinite`, finiteness of the set f⁻¹(η) is equivalent to the existence of affine opens V ∋ η in Y and U in X such that f⁻¹(η) ⊆ U ⊆ f⁻¹(V) and `f.resLE V U _` is finite. With quasi-compactness of f in addition, `finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict` instead equates fibre finiteness with finiteness of the restriction `f ∣_ V` of f over the whole inverse image of some affine neighbourhood V of η.

In the first forward direction the finite fibre is discrete and consists of source component generic points. Put them in a single affine open of the inverse image of an affine base chart; the finite fibre over the corresponding minimal prime gives a localization of the section-ring map that is finite on a principal neighbourhood. For the second direction, quasi-compactness allows further shrinking the base around η to miss the image of the complement of the chosen source open. Both reverse implications use finiteness of fibres of finite morphisms. The characterization by finitely many affine opens without quasi-separatedness, listed first in the module docstring, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02NW](https://stacks.math.columbia.edu/tag/02NW) | `finite_preimage_singleton_iff_exists_affine_opens_isFinite` | condition (3) |
| [02NW](https://stacks.math.columbia.edu/tag/02NW) | `finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict` | condition (4) |
| [03S1](https://stacks.math.columbia.edu/tag/03S1) | `finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict` | forward direction over an affine open |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/GenericallyFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 17 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.basicOpen_finset_prod_le`, `AlgebraicGeometry.finite_cover_forward`, `AlgebraicGeometry.finite_preimage_singleton_iff_exists_affine_cover_isFinite`, `AlgebraicGeometry.mem_basicOpen_finset_prod`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
