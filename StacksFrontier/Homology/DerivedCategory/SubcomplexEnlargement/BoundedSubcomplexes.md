# Enlarging subcomplexes with cardinal bounds

Module `StacksFrontier.Homology.DerivedCategory.SubcomplexEnlargement.BoundedSubcomplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Families of termwise submodules stable under the differentials define subcomplexes (`complexOfSubmodules`) with monic inclusions (`complexOfSubmodulesι`, `complexOfSubmodulesι_mono`). Closing chosen sets of generators under taking spans and their differential images keeps a termwise cardinal bound `κ` when `κ` is infinite and at least the cardinality of the ring. A map of complexes whose components have image inside that of a monomorphism factors through it (`exists_lift_of_range_subset`).

For a ring map `f : A → B`, monomorphisms `M₁ ⟶ M` and `N₁ ⟶ N` of cochain complexes of `A`- and `B`-modules, and a map `b` from the degreewise extension of scalars of `M` to `N`, `exists_compatible_enlargement_cardinal_le` takes termwise sets `s` and `t` containing the images of `M₁` and `N₁`, all of cardinality at most an infinite `κ` that also bounds `A` and `B`. It gives subcomplexes `M₂` of `M` and `N₂` of `N` containing `M₁`, `N₁`, `s` and `t`, a map from the extension of scalars of `M₂` to `N₂` compatible with `b`, and the bound `κ` on the disjoint union of all terms of `M₂` and `N₂`. The file also gives bounds for terms of tensor products (`mk_tensorRight_term_le`) and for homology (`mk_homology_le_mk_term`), the lemma `comparison_square` on natural comparisons of squares, and proves that homology of complexes of modules, in a universe at least that of the ring, preserves filtered colimits (`homology_preservesFilteredColimits`).

## References

Stacks Tag 0GYI.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargement/BoundedSubcomplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 32 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SubcomplexEnlargement.countable_union_cardinal_bound`, `Stacks.SubcomplexEnlargement.differentialSpan_le`, `Stacks.SubcomplexEnlargement.exists_subcomplex_cardinal_le`, `Stacks.SubcomplexEnlargement.extendScalarsComplex_preservesColimitsOfShape`, `Stacks.SubcomplexEnlargement.imageSubobject_le_of_isIso`, `Stacks.SubcomplexEnlargement.kernel_comp_eq_zero_of_square`, `Stacks.SubcomplexEnlargement.stage_all_degrees`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
