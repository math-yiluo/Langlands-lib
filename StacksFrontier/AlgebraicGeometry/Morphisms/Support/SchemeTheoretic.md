# Scheme-theoretic support and descent of a finite-type module

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.SchemeTheoretic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type quasi-coherent module F, the scheme-theoretic support `schemeTheoreticSupport F` is an ideal sheaf, cut out on each affine open by the annihilator of its section module. Finite generation makes annihilators commute with localization, by flat base change (`map_annihilator_of_isLocalizedModule`), so the ideals define an ideal sheaf (`map_annihilator_sections_basicOpen`); `schemeTheoreticSupport_ideal` records the affine formula. The closed subscheme has underlying support exactly the points with nonzero module stalks (`supp_eq_support_schemeTheoreticSupport`): on an affine open the zero locus of the annihilator is the support of the module of sections (`mem_zeroLocus_annihilator_iff`), which is compared with the stalks by `mem_support_sections_iff_mem_supp`.

Pulling the module back to its scheme-theoretic support and then pushing forward recovers the original module by the adjunction unit, since the defining ideal acts by zero (`smul_eq_zero_of_subschemeι_app_eq_zero`, `isIso_unit_app_schemeTheoreticSupport`, `pushforwardPullbackSchemeTheoreticSupportIso`). This gives a finite-type quasi-coherent module on the closed subscheme with the required direct image (`exists_module_on_schemeTheoreticSupport`). Any module there with that same direct image identifies with this pullback and is of finite type (`isoPullback_of_pushforwardIso`, `module_on_schemeTheoreticSupport_isFiniteType`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05JU](https://stacks.math.columbia.edu/tag/05JU) | `schemeTheoreticSupport` | the closed subscheme |
| [05JV](https://stacks.math.columbia.edu/tag/05JV) | `schemeTheoreticSupport` | the scheme-theoretic support |
| [05JU](https://stacks.math.columbia.edu/tag/05JU) | `schemeTheoreticSupport_ideal` | part (1): affine annihilator formula |
| [05JU](https://stacks.math.columbia.edu/tag/05JU) | `exists_module_on_schemeTheoreticSupport` | existence of the descended module |
| [05JU](https://stacks.math.columbia.edu/tag/05JU) | `module_on_schemeTheoreticSupport_isFiniteType` | part (3): finite type |
| [05JU](https://stacks.math.columbia.edu/tag/05JU) | `supp_eq_support_schemeTheoreticSupport` | part (4): support on the ambient scheme |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/SchemeTheoretic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 14 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.module_on_schemeTheoreticSupport_isQuasicoherent`, `AlgebraicGeometry.Scheme.Modules.module_on_schemeTheoreticSupport_support`, `AlgebraicGeometry.Scheme.Modules.module_on_schemeTheoreticSupport_unique`, `AlgebraicGeometry.Scheme.Modules.schemeTheoreticSupport_isSmallest`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
