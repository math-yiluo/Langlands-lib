# Weak Serre subcategories

Module `StacksCore.CategoryTheory.Abelian.SerreClass.Weak`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

For an object property `P` in an abelian category, `CategoryTheory.ObjectProperty.IsWeakSerreClass` requires a zero object, closure under isomorphisms and extensions, and closure under kernels and cokernels of morphisms between objects satisfying `P`. A Serre class is weak Serre: kernels are subobjects and cokernels are quotients.

`CategoryTheory.ObjectProperty.isWeakSerreClass_iff_prop_obj₂_of_exact` characterizes this condition by nonemptiness and the five-term test: in every exact sequence `A₀ → A₁ → A₂ → A₃ → A₄`, if the four outer terms satisfy `P`, then so does `A₂`. The forward implication, `CategoryTheory.ObjectProperty.prop_obj₂_of_exact`, writes `A₂` as an extension of the kernel of `A₃ → A₄` by the cokernel of `A₀ → A₁`. In the reverse direction, special five-term sequences first force the zero object, then give the closure conditions by adjoining zeros to isomorphisms, kernel and cokernel sequences, and short exact sequences.

The inclusion of the full subcategory preserves finite limits and finite colimits by preservation of kernels and cokernels, respectively: `CategoryTheory.ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass` and `CategoryTheory.ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass`.

## Watch for

The closure conditions do not require closure under arbitrary subobjects or quotients. Nonemptiness is a separate hypothesis of the five-term characterization.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0754](https://stacks.math.columbia.edu/tag/0754) | `IsWeakSerreClass` | conditions (1)-(4), as the definition |
| [0754](https://stacks.math.columbia.edu/tag/0754) | `preservesFiniteLimits_ι_of_isWeakSerreClass` | moreover: the inclusion functor preserves finite limits |
| [0754](https://stacks.math.columbia.edu/tag/0754) | `preservesFiniteColimits_ι_of_isWeakSerreClass` | moreover: the inclusion functor preserves finite colimits |
| [02MO](https://stacks.math.columbia.edu/tag/02MO) | `prop_obj₂_of_exact` | part 2 |
| [0754](https://stacks.math.columbia.edu/tag/0754) | `isWeakSerreClass_iff_prop_obj₂_of_exact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Abelian/SerreClass/Weak.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.abelian_of_isWeakSerreClass`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
