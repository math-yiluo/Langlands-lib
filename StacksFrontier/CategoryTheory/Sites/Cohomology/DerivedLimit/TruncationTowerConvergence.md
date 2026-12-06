# The convergence criterion for a derived truncation tower

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationTowerConvergence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lower truncations `τ_{≥ -n}E` of an unbounded derived object `E` of sheaves of `O`-modules on a site form a tower with a natural map from `E` to a derived inverse limit. `isIso_to_isDerivedLimit_truncationGETower` (Tag 0D6M) proves that this map is invertible under the following hypotheses: `O` is any sheaf of rings and its modules have enough injectives; a set `B` of objects covers every object; each `V ∈ B` has a degree bound `ℤ → ℤ` and a cofinal set of coverings, on whose members `Hᵖ(V_i, H^{m-p}(E)) = 0` whenever `p` exceeds the bound at `m`; and the product of the tower exists. The derived limit is given by its distinguished triangle, and the map `c` must have the truncation maps as its components. The same theorem is tagged for Tag 0D6N, the constant-bound case, by taking the bound at `V` to be `max d_V m`.

The proof is local and degreewise. Fix `m`. Since `E ⟶ τ_{≥ -n}E` is an isomorphism on `H^m` once `-n ≤ m`, and a map of sheaves of modules that is bijective on sections over the members of `B` is an isomorphism, it suffices to find for each `V ∈ B` a stage `N` with `-N ≤ m` at which `H^m(L) ⟶ H^m(τ_{≥ -N}E)` is injective on sections over `V`. `N` is chosen from the bounds at `m - 1`, `m`, `m + 1`, so that the triangles `H^{-n-1}(E)[n+1] ⟶ τ_{≥ -(n+1)}E ⟶ τ_{≥ -n}E` make the tower constant on `H^{m-1}` and `H^m` after evaluation over every member of every distinguished covering of `V`. The tower is represented by injective complexes, whose product computes the derived product; the difference map is then surjective on `H^{m-1}`, which gives injectivity over those members, and since the sheafified presheaf cohomology is `H^m`, cofinality of the coverings carries it to sections over `V`.

Two public isomorphisms on classical right derived functors are also in the file: `rightDerivedExactPostcompositionIso`, `G (Rⁿ F M) ≅ Rⁿ (F ⋙ G) M` for `G` additive and exact, and `rightDerivedIsoOfFunctorIso`, which gives `Rⁿ F ≅ Rⁿ G` from `F ≅ G`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D6M](https://stacks.math.columbia.edu/tag/0D6M) | `isIso_to_isDerivedLimit_truncationGETower` |  |
| [0D6N](https://stacks.math.columbia.edu/tag/0D6N) | `isIso_to_isDerivedLimit_truncationGETower` | the constant-bound case, by taking the degree bound at V to be max d_V m |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 2.5.2 | `rightDerivedExactPostcompositionIso` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationTowerConvergence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 39 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.isZero_moduleEvaluationRightDerived_of_isZero_moduleCohomology`, `Stacks.Cohomology.moduleCohomologyToPresheafModuleRightDerivedIso`, `Stacks.Cohomology.moduleCohomologyToPresheafRightDerivedIso`, `Stacks.Cohomology.moduleCohomologyToUnderlyingRightDerivedIso`, `Stacks.Cohomology.moduleDerivedSectionsPresheaf`, `Stacks.Cohomology.moduleHomotopySectionsPresheaf_hasRightDerivedFunctor`, `Stacks.Cohomology.moduleSheafificationCohomologyPresheafIso`, `Stacks.Cohomology.moduleTotalDerivedHomologyPostcompIso`, `Stacks.Cohomology.presheafModuleEvaluationToAddCommGrp`, `Stacks.Cohomology.rightDerivedSingleIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
