# Bounded-above flat complexes and filtered colimits

Module `StacksFrontier.Homology.KFlat.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A bounded-above complex of flat modules over a commutative ring is K-flat by `kFlat_of_flat`. The proof tests tensoring against an acyclic complex, writing that complex as the sequential colimit of its upper truncations. At the bounded stages the tensor bicomplex has acyclic columns and finite support in each total degree; exact sequential colimits then preserve the acyclicity result.

The theorem `kFlat_colimit` shows that filtered colimits of K-flat module complexes remain K-flat for the stated size bounds. Tensor totalization commutes with these colimits, which are exact in modules. The file also records the canonical sequence and colimit cocone of upper truncations.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064K](https://stacks.math.columbia.edu/tag/064K) | `kFlat_of_flat` |  |
| [06Y3](https://stacks.math.columbia.edu/tag/06Y3) | `kFlat_colimit` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.1.7 | `kFlat_of_flat` | (ii), modules over ring |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 25 are kept. The 2 left out are not needed by the results for which the extract is made: `CochainComplex.KFlat.homologyMap_eq_zero_iff`, `CochainComplex.KFlat.homologyπ_eq_zero_iff`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.acyclic_colimit` is `CochainComplex.StacksKFlat.acyclic_colimit` here; `CochainComplex.KFlat.acyclic_truncLE` is `CochainComplex.StacksKFlat.acyclic_truncLE` here; `CochainComplex.KFlat.finite_tensorBicomplex_support` is `CochainComplex.StacksKFlat.finite_tensorBicomplex_support` here; `CochainComplex.KFlat.hasExactColimitsOfShape_moduleCat` is `CochainComplex.StacksKFlat.hasExactColimitsOfShape_moduleCat` here; `CochainComplex.KFlat.isColimit_of_eventually_iso_components` is `CochainComplex.StacksKFlat.isColimit_of_eventually_iso_components` here; `CochainComplex.KFlat.kFlat_colimit` is `CochainComplex.StacksKFlat.kFlat_colimit` here; `CochainComplex.KFlat.kFlat_of_flat` is `CochainComplex.StacksKFlat.kFlat_of_flat` here; `CochainComplex.KFlat.preservesColimit_mapBifunctorObj` is `CochainComplex.StacksKFlat.preservesColimit_mapBifunctorObj` here; `CochainComplex.KFlat.preservesColimit_mapBifunctor_comp_totalFunctor` is `CochainComplex.StacksKFlat.preservesColimit_mapBifunctor_comp_totalFunctor` here; `CochainComplex.KFlat.preservesColimit_mapHomologicalComplex` is `CochainComplex.StacksKFlat.preservesColimit_mapHomologicalComplex` here; `CochainComplex.KFlat.preservesColimit_totalFunctor` is `CochainComplex.StacksKFlat.preservesColimit_totalFunctor` here; `CochainComplex.KFlat.preservesColimit_totalFunctorEval` is `CochainComplex.StacksKFlat.preservesColimit_totalFunctorEval` here; `CochainComplex.KFlat.tensorBicomplex` is `CochainComplex.StacksKFlat.tensorBicomplex` here; `CochainComplex.KFlat.tensorBicomplex_above_isZero` is `CochainComplex.StacksKFlat.tensorBicomplex_above_isZero` here; `CochainComplex.KFlat.tensorBicomplex_columns_acyclic` is `CochainComplex.StacksKFlat.tensorBicomplex_columns_acyclic` here; `CochainComplex.KFlat.tensorBicomplex_second_above_isZero` is `CochainComplex.StacksKFlat.tensorBicomplex_second_above_isZero` here; `CochainComplex.KFlat.tensorBicomplex_total_iso_tensor` is `CochainComplex.StacksKFlat.tensorBicomplex_total_iso_tensor` here; `CochainComplex.KFlat.tensorRightIsoTensorLeft` is `CochainComplex.StacksKFlat.tensorRightIsoTensorLeft` here; `CochainComplex.KFlat.tensorRight_acyclic` is `CochainComplex.StacksKFlat.tensorRight_acyclic` here; `CochainComplex.KFlat.total_acyclic_of_columns` is `CochainComplex.StacksKFlat.total_acyclic_of_columns` here; `CochainComplex.KFlat.truncLECocone` is `CochainComplex.StacksKFlat.truncLECocone` here; `CochainComplex.KFlat.truncLECocone_isColimit` is `CochainComplex.StacksKFlat.truncLECocone_isColimit` here; `CochainComplex.KFlat.truncLEMapSucc` is `CochainComplex.StacksKFlat.truncLEMapSucc` here; `CochainComplex.KFlat.truncLEMapSucc_comp_ι` is `CochainComplex.StacksKFlat.truncLEMapSucc_comp_ι` here; `CochainComplex.KFlat.truncLESequence` is `CochainComplex.StacksKFlat.truncLESequence` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
