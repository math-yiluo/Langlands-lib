# Tensor injectivity under module localization

Module `StacksFrontier.RingTheory.Module.Localization.UniversalInjectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A → B` be a map of commutative rings, `S ⊆ A` and `S' ⊆ B` submonoids, `f : M → M'` a `B`-linear map and `fₛ : N → N'` its localization at `S'`, pinned by `fₛ ∘ g = g' ∘ f` for localization maps `g`, `g'`. Let `Q` be an `A`-module with a localization `q : Q → Qₛ` at `S`. All statements are for one test module; quantified over `Q` they are statements about universal injectivity.

- `IsLocalizedModule.rTensor_injective_of_rTensor_injective` (item (1) of Stacks 05CM): if `f ⊗_A id_Q` is injective, so is `fₛ ⊗_A id_Q`. Here `fₛ ⊗_A id_Q` is the localization of `f ⊗_A id_Q` at `S'`, and localization preserves injectivity.
- `LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization` (item (2)): for an `A`-linear map `fₛ` between modules over `Aₛ = S⁻¹A`, `fₛ ⊗_A id_Q` is injective if and only if `fₛ ⊗_{Aₛ} id_{Qₛ}` is. The proof identifies `N ⊗_A Q` with `N ⊗_A Qₛ` (a localization at `S` of an already `S`-local module is bijective) and then with `N ⊗_{Aₛ} Qₛ`.
- `IsLocalizedModule.rTensor_injective_of_rTensor_injective_and_iff_extendScalars`, a restatement of `Stacks.Localization.UniversalInjectivity.solution`: both items together, when `N` and `N'` are also `Aₛ`-modules. No hypothesis relating `S` and `S'` is made.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05CM](https://stacks.math.columbia.edu/tag/05CM) | `IsLocalizedModule.rTensor_injective_of_rTensor_injective_and_iff_extendScalars` | Items (1) and (2) together, for one test module `Q`; the source's form is the closure over `Q`. |
| [05CM](https://stacks.math.columbia.edu/tag/05CM) | `IsLocalizedModule.rTensor_injective_of_rTensor_injective` | Item (1), for one test module `Q`; the source's form is the closure over `Q`. |
| [05CM](https://stacks.math.columbia.edu/tag/05CM) | `LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization` | Item (2), for one test module `Q` and one localization `S⁻¹Q` of it; stated for an `A`-linear map between `S⁻¹A`-modules, of which the source's `B`-linear map between `(S')⁻¹B`-modules is a case. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.3.1 | `bijective_of_isLocalizedModule_id_left` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/Localization/UniversalInjectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
