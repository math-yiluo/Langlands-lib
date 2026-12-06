# Transporting bounded representatives to presheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.ChaoticModelTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with bottom topology the forgetful equivalence from sheaf modules to presheaf modules lifts to complexes (`chaoticComplexEquivalence`) and derived categories (`chaoticDerivedEquivalence`, via `mapDerivedCategory_isEquivalence_of_equivalence`) and commutes with localization up to isomorphism (`chaoticDerivedEquivalenceQIso`). It preserves the cardinal counting sections of a complex (`complexSectionSize_eq_presheaf`) and the least such cardinal among representatives of a derived object (`derivedObjectSize_eq_presheaf`). Transport across these equivalences of the sheaf-model result gives `exists_small_quasiIso_subcomplex_presheaf`: for a cardinal κ depending only on `C` and `R`, each complex of presheaves of modules representing K contains a monic quasi-isomorphic subcomplex with section size at most max(κ, size(K)). This transport does not apply to general sheafification.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYY](https://stacks.math.columbia.edu/tag/0GYY) | `exists_small_quasiIso_subcomplex_presheaf` | presheaf model |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/ChaoticModelTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 18 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.ModulesOnACategory.chaoticSheafPresheafEquivalence_inverse_additive`, `Stacks.ModulesOnACategory.chaoticSheafPresheafEquivalence_inverse_preservesFiniteColimits`, `Stacks.ModulesOnACategory.chaoticSheafPresheafEquivalence_inverse_preservesFiniteLimits`, `Stacks.ModulesOnACategory.forgetIsEquivalence`, `Stacks.ModulesOnACategory.forget_preservesFiniteColimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
