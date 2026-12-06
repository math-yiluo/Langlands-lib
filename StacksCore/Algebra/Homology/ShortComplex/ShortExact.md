# Short exact sequences

Module `StacksCore.Algebra.Homology.ShortComplex.ShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a preadditive category with homology, `CategoryTheory.ShortComplex.shortExact_mk_cokernel_π` makes a monomorphism `m` followed by its cokernel projection into a short exact sequence, assuming the cokernel exists. Dually, `CategoryTheory.ShortComplex.shortExact_mk_kernel_ι` makes the kernel inclusion followed by an epimorphism `e` into a short exact sequence, assuming the kernel exists.

Exactness comes from the cokernel or kernel universal property, respectively. The module docstring also describes an isomorphism of short exact sequences built from their second arrows in a balanced category, and says that the file records Tags 010E and 010J on Mathlib's `CategoryTheory.ShortComplex.ShortExact`; neither is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [010E](https://stacks.math.columbia.edu/tag/010E) | `CategoryTheory.ShortComplex.ShortExact` |  |
| [010J](https://stacks.math.columbia.edu/tag/010J) | `CategoryTheory.ShortComplex.ShortExact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Algebra/Homology/ShortComplex/ShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `CategoryTheory.ShortComplex.ShortExact.isoMk`, `CategoryTheory.ShortComplex.ShortExact.isoMk_hom_τ₁`, `CategoryTheory.ShortComplex.ShortExact.isoMk_hom_τ₂`, `CategoryTheory.ShortComplex.ShortExact.isoMk_hom_τ₃`, `CategoryTheory.ShortComplex.ShortExact.isoMk_inv_τ₁`, `CategoryTheory.ShortComplex.ShortExact.isoMk_inv_τ₂`, `CategoryTheory.ShortComplex.ShortExact.isoMk_inv_τ₃`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
