# Quasi-coherence of sections supported on a closed subset

Module `StacksFrontier.AlgebraicGeometry.Divisors.SupportedSections.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Z be a closed subset of a scheme X whose complement is retrocompact, and let F be a quasi-coherent module. The theorem `supportedSectionsSubmodule_isQuasicoherent` proves that the submodule of sections supported on Z is quasi-coherent.

For the open inclusion j of the complement, sections supported on Z are exactly those vanishing on restriction to the complement. The proof identifies this submodule sectionwise with the kernel of the adjunction unit F → j_*j^*F. Retrocompactness gives quasi-compactness of j, so the pushforward of the restricted module is quasi-coherent. The result then follows from quasi-coherence of the kernel.

The affine torsion description mentioned in the module docstring is not a result of this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07ZP](https://stacks.math.columbia.edu/tag/07ZP) | `supportedSectionsSubmodule_isQuasicoherent` | supported_sections_is_quasicoherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/SupportedSections/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.basicOpen_subset_diff_of_mem`, `AlgebraicGeometry.mem_supportedSectionsSubmodule_iff_exists_pow_le_annihilator`, `AlgebraicGeometry.res_basicOpen_eq_zero_of_pow_smul_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
