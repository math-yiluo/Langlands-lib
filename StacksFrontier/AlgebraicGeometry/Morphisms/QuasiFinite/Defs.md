# Pointwise and local quasi-finiteness

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.quasiFiniteAt f x` combines finite type at x with quasi-finiteness of the stalk map (`f.QuasiFiniteAt x`). By `quasiFiniteAt_iff_exists_affineOpens`, this is equivalent to having affine opens x ∈ V ⊆ f⁻¹(U) on which the section-ring map is finite type and quasi-finite at the prime of x. This uses the isomorphism of the stalk map with the localized map.

`forall_quasiFiniteAt_iff` equates pointwise quasi-finiteness everywhere with `LocallyOfFiniteType` together with `LocallyQuasiFinite`: the respective pointwise clauses give finite type on affine neighbourhoods and discreteness of fibres. No quasi-compactness is asserted. The module docstring also lists characterizations of quasi-finite and locally quasi-finite morphisms by discrete fibres, quasi-compactness and open coverings; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01TD](https://stacks.math.columbia.edu/tag/01TD) | `quasiFiniteAt` | part (1) |
| [01TD](https://stacks.math.columbia.edu/tag/01TD) | `quasiFiniteAt_iff_exists_affineOpens` | part (1), affine-neighbourhood characterization |
| [01TD](https://stacks.math.columbia.edu/tag/01TD) | `forall_quasiFiniteAt_iff` | part (2), pointwise characterization |
| [01TD](https://stacks.math.columbia.edu/tag/01TD) | `AlgebraicGeometry.LocallyOfFiniteType` | the local finite-type condition in parts (2) and (3) |
| [01TD](https://stacks.math.columbia.edu/tag/01TD) | `AlgebraicGeometry.LocallyQuasiFinite` | the fiber-isolation condition in parts (2) and (3) |
| [01TD](https://stacks.math.columbia.edu/tag/01TD) | `AlgebraicGeometry.QuasiCompact` | the quasi-compact condition in part (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finiteType_and_quasiFinite_stableUnderCompositionWithLocalizationAwaySource`, `AlgebraicGeometry.instHasRingHomPropertyLocallyQuasiFiniteConditionsAndFiniteTypeQuasiFinite`, `AlgebraicGeometry.locallyQuasiFiniteConditions`, `AlgebraicGeometry.locallyQuasiFinite_conditions_resLE`, `AlgebraicGeometry.locallyQuasiFinite_conditions_tfae`, `AlgebraicGeometry.quasiFinite_conditions_iff_forall_quasiFiniteAt_and_quasiCompact`, `AlgebraicGeometry.quasiFinite_conditions_iff_isDiscrete_fibers`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
