# Constructibility and projectivity for geometrically integral fibres

Module `StacksFrontier.RingTheory.GeometricallyIntegral.ReducedFibreFromSmoothLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Algebra.projective_of_geometricallyIntegral_fibres`: let `R → S` be flat and of finite presentation, with `S ⊗[R] κ(p)` geometrically integral over `κ(p)` for every prime `p` of `R`. Then `S` is a projective `R`-module. It applies `Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible_reduced` with its hypothesis, constructibility of the geometrically reduced fibre locus over a Noetherian base, supplied by `Algebra.isConstructible_geometricallyReducedFibreLocus'`.
- `Algebra.isConstructible_geometricallyIntegralFibreLocus_of_finiteType`: for a Noetherian ring `A` and a finite-type `A`-algebra `C`, the geometrically integral fibre locus is constructible in `Spec A`, as the intersection of the geometrically irreducible and geometrically reduced fibre loci, each constructible by `Algebra.isConstructible_geometricallyIrreducibleFibreLocus_of_finiteType` and `Algebra.isConstructible_geometricallyReducedFibreLocus'`.

The module docstring also announces `PrimeSpectrum.exists_fin_basicOpen_cover` and the smooth-locus argument for the reduced fibre locus; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05FT](https://stacks.math.columbia.edu/tag/05FT) | `projective_of_geometricallyIntegral_fibres` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/ReducedFibreFromSmoothLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Algebra.exists_ne_zero_basicOpen_subset_geometricallyReducedFibreLocus_of_smoothLocus`, `PrimeSpectrum.exists_fin_basicOpen_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
