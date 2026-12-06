# The product total complex of a resolution of complexes

Module `StacksFrontier.Algebra.Homology.AbelianGroupComplexResolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K be a cochain complex indexed by natural numbers whose terms are integer-indexed cochain complexes of abelian groups (a `HomologicalComplex₂` of `AddCommGrpCat`). The product total complex `HomologicalComplex₂.productTotal` uses the product along each diagonal, with the differential of the inner complex multiplied by the parity sign of the outer index. An augmentation ε from a complex M to column zero whose further composite is zero gives a map `toProductTotal` from M into this total complex.

`HomologicalComplex₂.quasiIso_toProductTotal` (Tag 09J0) assumes the augmented complex of complexes is acyclic and that it is still acyclic after taking the cokernels of the degreewise outgoing inner differentials. These hypotheses give exact augmented rows in cohomology. For surjectivity on cohomology, the first column of a total cocycle first yields a cocycle of M up to a correction. The remaining primitive is then built component by component, adjusting each choice by a cocycle using row exactness. For injectivity the degreewise cokernel exactness at the first column shows that a cocycle from M mapping to a boundary was already a boundary. The two halves are combined by `quasiIsoAt_of_elements`, an element-wise criterion for a map of complexes of abelian groups to be a quasi-isomorphism in a given degree. The file also proves that the free abelian group on an abelian group covers it (`epi_freeCover`) and that maps out of a free abelian group are determined on generators (`freeCover_hom_ext`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09J0](https://stacks.math.columbia.edu/tag/09J0) | `quasiIso_toProductTotal` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/AbelianGroupComplexResolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
