# The determinant line as an exterior annihilator

Module `StacksFrontier.Algebra.Module.Projective.Determinant.Basic.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `M` finite projective over a commutative ring `R`, `ProjectiveDeterminant.determinant_submodule_eq_annihilator` identifies the determinant line inside the exterior algebra `⋀M` of `M` with the set of `x ∈ ⋀M` such that `ι(m) * x = 0` for every `m ∈ M`, that is, with the intersection of the kernels of left multiplication by the `ι(m)`, where `ι : M → ⋀M` is the degree-one inclusion.

The proof checks the equality after localization at each maximal ideal. Exterior base change identifies the localized exterior algebra with that of the localized module, and the idempotents of the rank strata select the top exterior power of the resulting finite free module. For a finite free module, contraction against the dual basis identifies the common kernel of multiplication by its basis vectors with the top exterior power. A finite generating family for `M` suffices to impose all annihilation conditions; localization is exact and respects the resulting finite kernel intersection. The theorem concerns the determinant submodule, not the scalar determinant of an endomorphism. The module docstring also announces the compatibility of the determinant with localization and the identity `det (1 + a ∘ b) = det (1 + b ∘ a)`; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FJA](https://stacks.math.columbia.edu/tag/0FJA) | `determinant_submodule_eq_annihilator` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/Determinant/Basic/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 21 are kept. The 5 left out are not needed by the results for which the extract is made: `ProjectiveDeterminant.det_baseChange_atPrime`, `ProjectiveDeterminant.det_localization`, `ProjectiveDeterminant.det_one_add_comp_comm`, `ProjectiveDeterminant.localExteriorMap_map`, `ProjectiveDeterminant.localizedModule_map_id_add_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
