# Countably generated submodules and scalar extension

Module `StacksFrontier.RingTheory.Module.CountablyGenerated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be an `R`-algebra and `M` an `R`-module; the base change is written `S ⊗[R] M`, and the image of `S ⊗[R] P` for a submodule `P ⊆ M` is `P.baseChange S`.

- `Submodule.IsCountablyGenerated p`: `p` is the span of a countable set (finite sets included).
- `Submodule.isCountablyGenerated_biSup`: a supremum of countably generated submodules over a countable index set is countably generated.
- `exists_countablyGenerated_of_le_baseChange` (Stacks 05A7): every countably generated `S`-submodule `Q` of `S ⊗[R] M` lies in `P.baseChange S` for some countably generated `R`-submodule `P` of `M`. Each generator of `Q` is a finite sum of pure tensors; `P` is spanned by their second factors.
- `mem_iSup_of_support_subset`: for a direct-sum decomposition, an element whose components vanish outside `J` lies in `⨆ i ∈ J, Q i`.
- `exists_countablyGenerated_baseChange_eq_iSup_of_internal_directSum` (Stacks 05A8): if `S ⊗[R] M` is the internal direct sum of countably generated `S`-submodules `Qᵢ`, then every countably generated `R`-submodule `N` of `M` lies in a countably generated `N'` with `N'.baseChange S = ⨆_{i ∈ I'} Qᵢ` for some set `I'` of indices.

The last proof iterates a step: from a countable set of elements of `M`, take the countably many indices where some `1 ⊗ m` has a nonzero component, and enlarge the set by 05A7 so that its base change contains these summands. The union over all steps gives `N'` and `I'`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05A8](https://stacks.math.columbia.edu/tag/05A8) | `exists_countablyGenerated_baseChange_eq_iSup_of_internal_directSum` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/CountablyGenerated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `exists_countablyGenerated_submodule_le_baseChange_range`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
