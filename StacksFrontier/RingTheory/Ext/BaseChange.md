# Flat scalar extension and Ext adjunction

Module `StacksFrontier.RingTheory.Ext.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map `f : R →+* R'`, an `R`-module `M` and an `R'`-module `N'`, `extendScalarsExtComparison f M N' i` is the comparison `Ext^i_{R'}(M ⊗_R R', N') → Ext^i_R(M, N')`, with `N'` restricted to `R`: apply the exact functor of restriction of scalars to Ext, then precompose with the unit `M → M ⊗_R R'` of the extension–restriction adjunction. The rings may lie in independent universes; the modules lie in `ModuleCat.{max uS v}` and `R` is assumed `Small.{max uS v}`. `extFlatBaseChangeComparison` is the same map with all universes `0`.

`extendScalarsExtComparison_bijective` (Stacks 087N): if `f` is flat, the comparison is bijective in every degree `i`. In degree zero (`extendScalarsExtComparison_zero_bijective`) it is the adjunction bijection. The higher degrees follow by induction on `i`, shifting dimension along a short exact sequence `0 → K → P → M → 0` with `P` projective: extension of scalars is exact because `f` is flat and preserves projectives, and the five lemma applies to the two long exact Ext sequences. This step is proved for a general adjunction `L ⊣ G` (private).

The instance `restrictScalars_preservesFiniteColimits` records that restriction of scalars preserves finite colimits, being a left adjoint.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [087N](https://stacks.math.columbia.edu/tag/087N) | `extendScalarsExtComparison_bijective` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 7.1.3 | `restrictScalars_preservesFiniteColimits` | partial |
| SGA | 4 IV 11.1.6 | `restrictScalars_preservesFiniteColimits` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ext/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 9 are kept. The 9 left out are not needed by the results for which the extract is made: `comparison_apply_eq_comp`, `extFlatBaseChangeComparison_naturality_delta`, `extFlatBaseChangeComparison_naturality_mor`, `extendScalars_additive_of_flat`, `extendScalars_preservesFiniteColimits`, `extendScalars_preservesFiniteLimits_of_flat`, `extendScalars_preservesProjectiveObjects`, `flat_base_change_ext`, `flat_base_change_ext_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
