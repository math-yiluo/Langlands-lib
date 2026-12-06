# Quasi-coherent cohomology with flat restrictions

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.QuasiCoherentCohomologyUnderFlatRestrictions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isQC_iff_hasQuasicoherentCohomology`: on a ringed site with bottom topology and flat restriction homomorphisms, for any derived base-change data `bc`, a derived object satisfies the cartesian comparison test (`IsQC bc`) exactly if all its cohomology modules are quasi-coherent (`hasQuasicoherentCohomology`). In `isIso_comparison_iff`, for any exact left adjoint `E` of restriction of scalars along `O(V) → O(U)`, the comparison at `K` is invertible exactly when the section base-change map `sectionsBaseChange` (the adjoint transpose of restriction) is invertible on every cohomology object of `K`; the choice of left adjoint does not matter by `isIso_homEquiv_symm_iff`. Flatness makes extension of scalars exact, so this applies with `E` extension of scalars. These degreewise tests are the universal-arrow criterion for quasi-coherence on the chaotic site.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GZR](https://stacks.math.columbia.edu/tag/0GZR) | `isQC_iff_hasQuasicoherentCohomology` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/QuasiCoherentCohomologyUnderFlatRestrictions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
