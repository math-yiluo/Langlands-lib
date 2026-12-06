# A cofinal covering criterion for local equivalence

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.LocallyBijectiveHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`w_of_cofinal_local_isomorphisms`: let B be a class of objects such that every object has a covering by members of B, and let each V in B carry a cofinal system of coverings. A map φ of presheaves of abelian groups is locally bijective if, over each V in B, it factors as a map that is invertible on all members of the distinguished coverings of V followed by a locally bijective map; the factorization may depend on V. Covering an object by members of B and refining by distinguished coverings, on which the first factor is invertible, proves local injectivity and local surjectivity.

The two auxiliary lemmas are `mem_of_pullback_mem_preZeroHypercover` (a sieve is covering if its pullbacks to the members of a covering family are) and `CofinalCoveringSystem.exists_cov_arrows_mem` (a covering sieve contains all members of some distinguished covering).

The module docstring also announces the identification of homology sheaves with sheafified presheaf homology and the resulting criterion for homology isomorphisms; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 IV 4.2.3 | `mem_of_pullback_mem_preZeroHypercover` | (C 5) |
| SGA | 4 II 1.1 | `mem_of_pullback_mem_preZeroHypercover` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/LocallyBijectiveHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.isIso_homologyMap_iff_w`, `Stacks.Cohomology.isIso_presheaf_homologyMap_app_of_evaluation`, `Stacks.Cohomology.sheafificationComplexHomologyIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
