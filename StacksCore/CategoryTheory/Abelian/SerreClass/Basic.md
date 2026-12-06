# Product closure of object properties

Module `StacksCore.CategoryTheory.Abelian.SerreClass.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `P` be an object property in an abelian category. The instance `CategoryTheory.ObjectProperty.instIsClosedUnderBinaryProductsOfIsClosedUnderExtensionsOfIsClosedUnderIsomorphisms_stacksCore` says that if `P` is closed under extensions and isomorphisms, it is closed under binary products. The biproduct of two objects satisfying `P` is their split extension, and every binary product is isomorphic to that biproduct.

The instance `CategoryTheory.ObjectProperty.instIsClosedUnderFiniteProductsOfContainsZeroOfIsClosedUnderExtensionsOfIsClosedUnderIsomorphisms_stacksCore` adds the hypothesis that `P` contains a zero object, giving closure under finite products from the zero object and binary products. Neither instance assumes closure under arbitrary subobjects or quotients.

The module docstring also describes a proof that `IsSerreClass` agrees with the exactness condition of Tag 02MO (Tag 02MP); it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02MO](https://stacks.math.columbia.edu/tag/02MO) | `CategoryTheory.ObjectProperty.IsSerreClass` | part 1, packaged as closure under subobjects, quotients and extensions. |
| [02MQ](https://stacks.math.columbia.edu/tag/02MQ) | `instIsSerreClassInverseImageOfPreservesFiniteLimitsOfPreservesFiniteColimits` | the objects killed by an exact functor are `Functor.kernel F`, which is by definition the inverse image along `F` of the Serre class of zero objects. So the tag is the composition of this instance with `instIsSerreClassIsZero`, and needs no proof of its own: `inferInstance` closes it. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Abelian/SerreClass/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.abelian_of_isSerreClass`, `CategoryTheory.ObjectProperty.containsZero_of_prop_X₂_of_exact`, `CategoryTheory.ObjectProperty.isClosedUnderExtensions_of_prop_X₂_of_exact`, `CategoryTheory.ObjectProperty.isClosedUnderQuotients_of_prop_X₂_of_exact`, `CategoryTheory.ObjectProperty.isClosedUnderSubobjects_of_prop_X₂_of_exact`, `CategoryTheory.ObjectProperty.isSerreClass_iff_prop_X₂_of_exact`, `CategoryTheory.ObjectProperty.preservesFiniteLimits_ι`, `CategoryTheory.ObjectProperty.prop_zero_of_prop_X₂_of_exact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
