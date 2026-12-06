# Base change for the extended Čech complex

Module `StacksFrontier.RingTheory.Cech.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring, f₁, …, f_r in R, M an R-module, R → S a ring map, gᵢ the image of fᵢ in S and N = S ⊗_R M. The extended alternating Čech complex commutes with this base change, with no flatness hypothesis. All declarations are in the namespace `Stacks.CechBaseChange`.

At a subset s of indices, `baseChangeS` is the S-linear map S ⊗_R M_{f|s} → N_{g|s}, c ⊗ (m/u) ↦ (c·(1 ⊗ m))/u, and `baseChangeS_bijective` shows that it is bijective, giving `baseChangeSEquiv`; this is the commutation of localization with base change. The R-linear maps `baseChangeR`, m/u ↦ (1 ⊗ m)/u, commute with the localization maps for s ⊆ t (`baseChangeR_comm_cechι`). Summing the maps `baseChangeR` over the subsets of size p gives `termBaseChangeR`, and its S-linear extension is `termBaseChangeS`, S ⊗_R C^p(f; M) → C^p(g; N), with inverse `termBaseChangeSInv` (`termBaseChangeS_bijective`, `termBaseChangeEquiv`), and `termBaseChangeS_comm_d` shows that these maps commute with the differentials.

`cechComplexBaseChange` is the complex with terms S ⊗_R C^p(f; M) and differentials id_S ⊗ d^p. `cechComplexBaseChangeIso` is an isomorphism of cochain complexes of S-modules from it to C^•(g; N), lifted to the universe of the source (`cechComplexBaseChangeTarget`), so that R, M and S may lie in different universes. `exists_cechComplexBaseChange_iso` (Tag 0G6I) states the existence of such an isomorphism whose degree-p component, after lowering the lift, is `termBaseChangeS` (`cechComplexBaseChangeIso_hom_f`).

For the empty subset the localizing submonoid is trivial (`cechSub_empty`), and `cechModEmptyEquiv` identifies M_{f|∅} with M, sending m/1 to m.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G6I](https://stacks.math.columbia.edu/tag/0G6I) | `exists_cechComplexBaseChange_iso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Cech/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 48 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.CechBaseChange.termBaseChangeEquiv_symm_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
