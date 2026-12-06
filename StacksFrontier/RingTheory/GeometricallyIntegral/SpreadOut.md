# Spreading failure of geometric reducedness

Module `StacksFrontier.RingTheory.GeometricallyIntegral.SpreadOut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Throughout, `D` is a Noetherian domain and `T` a finite-type `D`-algebra.

## Main results

- `Algebra.exists_ne_zero_disjoint_geometricallyReducedFibreLocus`: if the zero prime of `D` is not in `Algebra.geometricallyReducedFibreLocus D T`, some `f ≠ 0` in `D` has `D(f)` disjoint from that locus. It is the case of `Algebra.exists_ne_zero_disjoint_geometricallyReducedFibreLocus_of_not_isReduced`, which assumes a field `K` with `D → K` injective and `T ⊗[D] K` not reduced. A nonzero nilpotent of `K ⊗[D] T` involves finitely many elements of `K`; they lie in a finite-type subalgebra `E ⊆ K` with `E ⊗[D] T` free (`Algebra.exists_subalgebra_finiteType_free`, by generic freeness), and `E ⊗[D] T → K ⊗[D] T` is injective (`Algebra.subalgebraTensorMap_injective`). The nilpotent then lives in `E ⊗[D] T`; `Algebra.exists_ne_zero_forall_not_mem_geometricallyReducedFibreLocus_of_free` gives a basic open of `Spec E` whose primes contract outside the locus, and the next result passes to `Spec D`.
- `Algebra.exists_ne_zero_disjoint_of_forall_not_mem_comap`: let `E` be a finite-type `D`-algebra that is a domain with `D → E` injective, and `h ≠ 0` in `E` such that no prime of `D(h)` contracts into a set `Z ⊆ Spec D`. Then some `f ≠ 0` in `D` has `D(f)` disjoint from `Z`. The image of `D(h)` is constructible by Chevalley's theorem and contains the generic point, so `PrimeSpectrum.exists_ne_zero_basicOpen_subset_of_isConstructible` (a constructible subset of the spectrum of a domain containing the generic point contains a nonempty basic open) applies.
- `Algebra.isConstructible_geometricallyReducedFibreLocus_of_goodGeneric`: assume that for every Noetherian domain `D` and finite-type `T` whose generic fibre is geometrically reduced, some `f ≠ 0` has `D(f)` inside the geometrically reduced fibre locus. Then that locus is constructible for every finite-type algebra over a Noetherian ring; the first result supplies the other half of the dichotomy needed by `Algebra.isConstructible_geometricallyReducedFibreLocus`.

The file also has `Algebra.subalgebraTensorMap` (the map `E ⊗[D] T → K ⊗[D] T` for a subalgebra `E ⊆ K`), with `Algebra.subalgebraTensorMap_tmul`, `Algebra.mem_range_subalgebraTensorMap` and `Algebra.injective_algebraMap_subalgebra`.

## Watch for

The module docstring also announces the corresponding results for the geometrically integral fibre locus and conditional forms of Stacks 05FT; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 10.5.1 | `exists_ne_zero_disjoint_of_forall_not_mem_comap` | c) ⇒ d) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/SpreadOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 13 are kept. The 6 left out are not needed by the results for which the extract is made: `Algebra.exists_basicOpen_geometricallyIntegral_of_goodGeneric`, `Algebra.exists_basicOpen_subset_geometricallyIntegralFibreLocus_of_good_halves`, `Algebra.exists_ne_zero_disjoint_geometricallyIntegralFibreLocus`, `Algebra.exists_ne_zero_disjoint_geometricallyIntegralFibreLocus_of_not_isDomain`, `Algebra.projective_of_geometricallyIntegral_fibres_of_goodGeneric`, `Algebra.projective_of_geometricallyIntegral_fibres_of_good_halves`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
