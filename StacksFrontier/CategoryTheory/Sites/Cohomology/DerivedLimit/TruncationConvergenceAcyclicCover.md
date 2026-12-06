# Truncation convergence over a covering class of acyclic objects

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationConvergenceAcyclicCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose a class `B` of objects covers the ringed site, in the sense `J.HasEnoughObjects B`, and all cohomology sheaves of an unbounded derived object `E` have zero higher cohomology `Rᵖ Γ(V, -)`, `p > 0`, on every member `V` of `B`. Then `isIso_to_isDerivedLimit_truncGETower_of_acyclic` shows that the map `c : E ⟶ L` to a derived limit `L` of the tower `n ↦ τ_{≥ -n}E` is invertible. The derived limit is given by a distinguished triangle `L ⟶ ∏ τ_{≥ -n}E ⟶ ∏ τ_{≥ -n}E ⟶ L[1]` (assuming the product exists), and `c` composed with each projection must be the truncation map. This is Tag 0D6P with `d = 0`, as the docstring says.

The proof applies the general truncation tower convergence theorem with degree bound `0` and, as cofinal coverings of `V ∈ B`, all coverings with members in `B`. Two lemmas supply these: `exists_preZeroHypercover_of_hasEnoughObjects` gives a `B`-covering of every object indexed in `max u v`, and `exists_cover_nonempty_hom_of_hasEnoughObjects` refines any covering by a `B`-covering, by binding `B`-coverings of its members. `evaluation_additive` records that evaluation of sheaves of modules is additive. The module docstring also lists this cofinality packaged as a cofinal covering system; that packaging is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationConvergenceAcyclicCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CofinalCoveringSystem.ofHasEnoughObjects`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
