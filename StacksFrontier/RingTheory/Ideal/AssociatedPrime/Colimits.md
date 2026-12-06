# Exact colimits over pseudofiltered categories

Module `StacksFrontier.RingTheory.Ideal.AssociatedPrime.Colimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered`: let C be an abelian category with colimits of size w whose filtered colimits are exact (`AB5OfSize`), and J a w-small index category in which every span is completed by a commutative square (`hspan`) and every pair of parallel arrows is coequalized by some arrow (`hpar`). Then colimits of shape J in C are exact (`HasExactColimitsOfShape J C`).

The proof shows that each connected component of J is filtered, decomposes J as the disjoint union of its components, and writes a colimit over that union as the coproduct of the colimits over the components. Filtered colimits are exact by AB5, coproducts preserve monomorphisms by AB4, which is derived from AB5, and the equivalence of J with its decomposition transports exactness back to J.

The module docstring also announces computations of kernels for pushouts of modules and a non-injectivity counterexample over a span; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04B0](https://stacks.math.columbia.edu/tag/04B0) | `CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered` | Stated as `HasExactColimitsOfShape J C`, i.e. `colim : (J ⥤ C) ⥤ C` preserves finite limits, which for a left adjoint is exactness and is the form of `Stacks 00DB` the source asks for. The assumptions of `Stacks 002X` are spelled out because Mathlib has no predicate for a pseudofiltered category. Stated for an arbitrary abelian category with colimits of size `w` whose filtered colimits are exact, instead of the source's abelian groups, since the source's proof uses only that; AB4 is derived from AB5 rather than assumed. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/AssociatedPrime/Colimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 10 are kept. The 6 left out are not needed by the results for which the extract is made: `ModuleCat.ker_hom_comp_inl_and_ker_hom_inl_of_isPushout`, `ModuleCat.not_injective_hom_of_isColimit_binaryCofan_of_isPushout`, `comap_biprod_inl_range_biprod_lift`, `eq_zero_and_eq_zero_of_comp_eq_comp_of_isColimit_binaryCofan`, `ker_hom_inl_of_isPushout`, `range_biprod_lift_eq_ker_biprod_desc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
