# A principal neighborhood of a geometrically reduced generic fibre

Module `StacksFrontier.RingTheory.GeometricallyIntegral.SmoothGenericFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Throughout, `D` is a Noetherian domain with fraction field `F`, `T` a finite-type `D`-algebra, and "the generic fibre is geometrically reduced" means that the zero prime lies in `Algebra.geometricallyReducedFibreLocus D T`.

## Main results

- `Algebra.dense_smoothLocus_of_isGeometricallyReduced`: the smooth locus of a geometrically reduced algebra over a field is dense, since it contains every minimal prime.
- `Algebra.smoothLocus_eq_iUnion_basicOpen`: for an algebra of finite presentation, the smooth locus is the union of the basic opens `D(g)` with `Localization.Away g` smooth.
- `Algebra.eq_zero_of_forall_mul_eq_zero_of_dense`: in a reduced ring, if the basic opens `D(g i)` cover a dense subset of the spectrum, an element killed by every `g i` is zero.
- `Algebra.isGeometricallyReduced_fractionRing_tensorProduct`: if the generic fibre is geometrically reduced, then `F ⊗[D] T` is a geometrically reduced `F`-algebra.
- `Algebra.exists_smooth_away_dense_genericFibre`: if the generic fibre is geometrically reduced, there are finitely many `g j ∈ T` with each `T_{g j}` smooth over `D` such that no nonzero element of `F ⊗[D] T` is killed by all `1 ⊗ g j`. The smooth locus of `F ⊗[D] T` over `F` is dense and is the preimage of the smooth locus of `D → T`, because `D → F` is flat; finitely many of its basic opens cover it, the spectrum being Noetherian.
- `Algebra.isReduced_localizationAway_one_tmul_of_smooth`: if `T_g` is smooth over `D`, then `(K ⊗[D] T)_{1 ⊗ g}` is reduced for every field `K` over `D`.
- `Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus`: if the generic fibre is geometrically reduced, some `f ≠ 0` in `D` has `D(f)` inside the geometrically reduced fibre locus. The two previous results supply the hypotheses of `Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus_of_mulTuple`.
- `Algebra.isConstructible_geometricallyReducedFibreLocus'`: for a Noetherian ring `A` and a finite-type `A`-algebra `C`, the geometrically reduced fibre locus is constructible. The previous result is passed to `Algebra.isConstructible_geometricallyReducedFibreLocus_of_goodGeneric`, which supplies the other half of the generic-fibre dichotomy.

## Watch for

The module docstring also announces `Algebra.IsGeometricallyReduced.of_isLocalization`, results on the geometrically integral fibre locus and two examples with `k[X]/(X²)`; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/SmoothGenericFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `Algebra.FormallySmooth.of_isGeometricallyReduced`, `Algebra.IsGeometricallyReduced.of_isLocalization`, `Algebra.geometricallyReducedFibreLocus_self_eq_univ`, `Algebra.isConstructible_geometricallyIntegralFibreLocus_of_free_irreducible_half`, `Algebra.isConstructible_geometricallyIntegralFibreLocus_of_irreducible_goodGeneric`, `Algebra.notMem_geometricallyReducedFibreLocus_quotient_span_X_sq`, `Algebra.not_isReduced_quotient_span_X_sq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
