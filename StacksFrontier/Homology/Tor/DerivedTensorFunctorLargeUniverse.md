# Derived tensoring with a fixed object

Module `StacksFrontier.Homology.Tor.DerivedTensorFunctorLargeUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and a fixed object M of the derived category of R-modules, the file constructs the endofunctor of D(R) given by derived tensoring on the right with M. It works with unbounded ℤ-indexed cochain complexes of modules.

In `CochainComplex.DerivedTensor`, `derivedTensorProduct` chooses a K-flat resolution of a representative of M and descends tensoring on the right with that resolution from the homotopy category. On the homotopy category, `trightMap` gives the natural transformation between right tensor functors induced by a cochain map of the fixed factors.

Given a quasi-isomorphism K → P with K K-flat and an isomorphism from the derived image of P to M, `derivedTensorProduct_iso_lift_of_kFlat_resolution` proves existence of a natural isomorphism from `DerivedCategory.Qh ⋙ derivedTensorProduct M` to `Tright K ⋙ DerivedCategory.Qh`, tensoring by K followed by localization, both as functors on the homotopy category. For each specified comparison on the homotopy category it gives a unique isomorphism to the corresponding lifted endofunctor inducing that comparison.

Tensoring with a fixed K-flat complex preserves quasi-isomorphisms, so the functor descends through localization. The calculus of right fractions gives a common K-flat source for comparing two resolutions, and tensoring the two quasi-isomorphisms from it gives the comparison after localization.

The module universe can exceed the ring universe, and the derived category universe is chosen through `HasDerivedCategory`.

The module docstring announces that the functor commutes with shifts and is exact; these results are not in the file.

Tag 064M labels the construction and the comparison theorem. The table of references below cites SGA 4 XVII 4.1.7, part (i), for the construction over a ring.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064M](https://stacks.math.columbia.edu/tag/064M) | `derivedTensorProduct` |  |
| [064M](https://stacks.math.columbia.edu/tag/064M) | `derivedTensorProduct_iso_lift_of_kFlat_resolution` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.1.7 | `derivedTensorProduct` | (i), modules over ring |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedTensorFunctorLargeUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `CochainComplex.DerivedTensor.derivedTensorProduct_commShift`, `CochainComplex.DerivedTensor.derivedTensorProduct_isTriangulated`, `CochainComplex.DerivedTensor.trightMap_app`.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
