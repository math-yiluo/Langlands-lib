# A one-dimensional local domain dominating the base

Module `StacksFrontier.RingTheory.KrullAkizuki.DominatingDimOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A local Noetherian domain that is not a field has a one-dimensional local overring inside its own fraction field. The overring dominates the original ring and is essentially of finite type over it.

`exists_localSubring_isNoetherian_ringKrullDim_eq_one` constructs such an overring R′ for a local Noetherian domain R with fraction field K and hypothesis `hR : ¬ IsField R`. It gives R′ as a `LocalSubring K`, with Noetherian underlying ring of Krull dimension one. The inequality `LocalSubring.range (algebraMap R K) ≤ R'` encodes both inclusion and locality of the map. The definition `algebraOfRange` supplies the R-algebra structure on any subring containing the image of R by restricting the codomain of the algebra map.

`exists_subring_finiteType_height_one_prime` constructs a finite-type intermediate ring S and a height-one prime q contracting to the maximal ideal m of R. The proof chooses a generator x of m with maximal valuation in a dominating valuation ring and adjoins the ratios g/x for the generators g of m. In S the extended ideal mS lies in xS. Since x has valuation below one, xS lies in a prime of S, and the principal ideal theorem gives the height-one prime. Localizing S at q gives the required R′.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00P8](https://stacks.math.columbia.edu/tag/00P8) | `exists_localSubring_isNoetherian_ringKrullDim_eq_one` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/KrullAkizuki/DominatingDimOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
