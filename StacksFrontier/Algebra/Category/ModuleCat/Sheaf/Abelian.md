# Exactness of the forgetful functor on sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site `(C,J)`. Assume `HasSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat` in the section universe. The instance `Stacks.SheafOfModules.instPreservesFiniteColimitsToSheaf` proves that forgetting the module structure preserves finite colimits. It compares forgetting after module sheafification with sheafifying the underlying abelian presheaf; the counit identifies a sheaf with the sheafification of its underlying module presheaf.

`Stacks.SheafOfModules.exact_iff_toSheaf_exact` identifies exactness of a short complex of module sheaves with exactness of its image in abelian sheaves. The proof applies the exactness criterion for a faithful functor preserving finite limits and finite colimits. The abelian category structure on module sheaves is imported, not constructed here.

The module docstring also lists the kernel and cokernel comparisons `Stacks.SheafOfModules.toSheafKernelIso` and `Stacks.SheafOfModules.toSheafCokernelIso`, and says that Mathlib's `SheafOfModules.instAbelian` is registered here for Tag 03DA; neither the comparisons nor that registration is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03DA](https://stacks.math.columbia.edu/tag/03DA) | `instPreservesFiniteColimitsToSheaf` | exact forgetful functor |
| [03DA](https://stacks.math.columbia.edu/tag/03DA) | `exact_iff_toSheaf_exact` | exactness corresponds |
| [03DA](https://stacks.math.columbia.edu/tag/03DA) | `SheafOfModules.instAbelian` | abelian category |
| [03DA](https://stacks.math.columbia.edu/tag/03DA) | `SheafOfModules.instPreservesFiniteLimitsSheafAddCommGrpCatToSheaf` | exact forgetful functor |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 3.1.1 | `SheafOfModules.instAbelian` | more general |
| SGA | 3 I 4.7.1.1 | `SheafOfModules.instAbelian` | more general |
| SGA | 4 II 6.7 | `SheafOfModules.instAbelian` |  |
| SGA | 4 IV 11.1.2 | `SheafOfModules.instAbelian` | partial |
| SGA | 4 Vbis 2.4.0 | `SheafOfModules.instAbelian` | The fibers of Mod(E° |
| SGA | 4 XVII 2.2.6 | `SheafOfModules.instAbelian` | partial |
| SGA | 6 I 1.3 | `SheafOfModules.instAbelian` | partial |
| SGA | 4 V 3.5 | `SheafOfModules.instPreservesFiniteLimitsSheafAddCommGrpCatToSheaf` | left exactness of M ↦ ℳ |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Abelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.toSheafCokernelIso`, `Stacks.SheafOfModules.toSheafKernelIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
