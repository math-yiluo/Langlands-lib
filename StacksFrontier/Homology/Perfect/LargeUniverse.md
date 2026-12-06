# Perfect and compact objects in a larger module universe

Module `StacksFrontier.Homology.Perfect.LargeUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Perfection is invariant under isomorphisms in the derived category (`isPerfect_of_iso`) and is preserved by restriction of scalars along a ring isomorphism S ≃ R, with both rings `w`-small (`isPerfect_restrictScalars_ringEquiv`). The main result, `isPerfect_iff_isCompactObject_max` [Stacks, Tag 07LT], says that for a commutative ring R in universe `u`, an object of the standard derived category (`HasDerivedCategory.standard`) of R-modules in universe `max u v` is perfect if and only if it is compact (`StacksIsCompactObject`). The proof lifts the scalar ring to `ULift R`, which lives in the universe of its modules, via the equivalence `scalarLift` given by restriction along `ULift.ringEquiv`; the induced derived equivalence preserves compactness, perfect objects are transported in both directions by restriction along the ring isomorphism, and the equal-universe characterization over `ULift R` is applied.

The module docstring also announces exactness of countable products and preservation of coproducts by `Q`, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/LargeUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `StacksDraft.Perfect.moduleCat_hasExactLimitsOfShape_discrete_nat`, `StacksDraft.Perfect.preservesColimitsOfShape_discrete_Q_moduleCat`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
