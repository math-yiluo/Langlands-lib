# Equality of the smooth and regular loci over a perfect field

Module `StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Statement

Let `f : X → Spec k` be locally of finite type over a perfect field. `AlgebraicGeometry.smoothAt_locus_eq_regular_locus` identifies the locus where f is smooth, expressed by `InfinitesimalLifting.SmoothAt`, with the set of x for which `𝒪_{X,x}` is a regular local ring.

## Proof

On an affine neighbourhood of x, the stalk is a localization of a finite-type k-algebra at the corresponding prime. Perfectness gives the residue field separability condition for the local algebra characterization of formal smoothness by regularity. The infinitesimal lifting criterion identifies formal smoothness of the stalk map with smoothness at x. Reducedness is not required. The module docstring also announces openness of the smooth locus and its density for reduced schemes; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8X](https://stacks.math.columbia.edu/tag/0B8X) | `smoothAt_locus_eq_regular_locus` | equality of the smooth and regular loci |
| [0B8X](https://stacks.math.columbia.edu/tag/0B8X) | `AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_perfectField` | density of the smooth locus |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.15.2 | `smoothAt_locus_eq_regular_locus` | k perfect case |
| SGA | 1 II 5.4 | `smoothAt_locus_eq_regular_locus` | perfect k |
| EGA | 0 19.0.2 | `smoothAt_locus_eq_regular_locus` | more general |
| EGA | IV 17.15.5 | `smoothAt_locus_eq_regular_locus` | special case |
| SGA | 6 XIV 4.2 | `smoothAt_locus_eq_regular_locus` | Clause |
| SGA | 4½ Th_finitude 2.7 | `AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_perfectField` | Perfect-field clause |
| EGA | IV 17.15.12 | `AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_perfectField` | special case |
| EGA | IV 17.15.13 | `AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_perfectField` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Smooth/SmoothLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.dense_smoothAt_locus`, `AlgebraicGeometry.isOpen_smoothAt_locus`, `AlgebraicGeometry.smoothAt_locus_eq_coe_smoothLocus`, `AlgebraicGeometry.smoothAt_locus_eq_regular_locus_and_isOpen_and_dense`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 12 others belong to declarations left out.
