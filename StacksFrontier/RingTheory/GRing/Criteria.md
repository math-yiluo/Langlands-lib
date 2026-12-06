# Formal-fibre criteria for G-rings

Module `StacksFrontier.RingTheory.GRing.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A Noetherian ring is a G-ring (`StacksIsGRing`) when each local ring `R_p` maps regularly to its completion. The file gives criteria for this in terms of geometric regularity (`Algebra.StacksIsGeometricallyRegular`) of formal fibres.

## Main results

- `isGRing_iff_quotientCompletion_isGeometricallyRegular`: a Noetherian ring `R` is a G-ring if and only if, for all primes `q ⊆ p`, with `Q = R/q` and `S` the localization of `Q` at the image of `p`, the ring `Ŝ ⊗_Q κ(q)` (completion of `S` at the image of `p`) is geometrically regular over `κ(q)`. G-rings are identified with rings whose formal fibres have the property `geometricallyRegularProperty`, and a general quotient-completion criterion for such properties is applied.
- `quasiFinite_preserves_geometricallyRegular_formalFibers_and_isGRing`: let `R → S` be a finite-type map of Noetherian rings, quasi-finite at a prime `p'`, and `q' ⊆ p'` primes of `S` over `q ⊆ p` in `R`. If `R̂_p ⊗_R κ(q)` is geometrically regular over `κ(q)`, so is `Ŝ_{p'} ⊗_S κ(q')` over `κ(q')`; if every formal fibre of `R_p` is geometrically regular, so is every formal fibre of `S_{p'}`; and if `R → S` is quasi-finite and `R` is a G-ring, then `S` is a G-ring. It specializes the general ascent of formal-fibre properties along quasi-finite maps.
- `isGeometricallyRegular_formalFiber_mvPolynomial_mvPowerSeries`: let `k` be a field of prime characteristic `p`, `A ≅ k[[y₁,…,yₙ]][x₁,…,xₘ]` as `k`-algebras, `K` the fraction field of `A` and `q` a prime of `A`. Then `Â_q ⊗_A K` is geometrically regular over `K`. The proof shows that `Â_q ⊗_A L` is regular for every finite purely inseparable `L/K`, by induction over adjoined `p`-th roots, using derivations to keep regularity at each step.
- `isGRing_of_isPrecomplete_maximalIdeal`: a Noetherian local ring that is precomplete for its maximal ideal is a G-ring. By the first criterion it suffices to treat complete local domains; such a domain is finite and injective over a power-series ring over a field or a Cohen ring, the characteristic-zero case follows over a perfect fraction field, and characteristic `p` is the previous result with `m = 0`.

The file also has `Stacks.GRing.isGeometricallyRegular_of_perfectField` (a regular algebra over a perfect field is geometrically regular), `isRegularRing_of_isGeometricallyRegular`, `isGeometricallyRegular_of_algEquiv` and `charZero_of_isCohenRing` (a Cohen ring that is a domain has characteristic zero).

## Watch for

The module docstring also announces `isGRing_iff_finiteFree_formalFibers_isRegularRing` and cites Tag 07PQ; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07PN](https://stacks.math.columbia.edu/tag/07PN) | `isGRing_iff_quotientCompletion_isGeometricallyRegular` |  |
| [07PP](https://stacks.math.columbia.edu/tag/07PP) | `quasiFinite_preserves_geometricallyRegular_formalFibers_and_isGRing` |  |
| [07PR](https://stacks.math.columbia.edu/tag/07PR) | `isGeometricallyRegular_formalFiber_mvPolynomial_mvPowerSeries` |  |
| [07PS](https://stacks.math.columbia.edu/tag/07PS) | `isGRing_of_isPrecomplete_maximalIdeal` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 22.3.4 | `isGeometricallyRegular_formalFiber_mvPolynomial_mvPowerSeries` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GRing/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 56 declarations of the source file 44 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
