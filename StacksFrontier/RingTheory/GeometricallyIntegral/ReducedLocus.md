# A generic-fibre criterion for constructibility of reduced fibres

Module `StacksFrontier.RingTheory.GeometricallyIntegral.ReducedLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.fibreLocus A C P`: for a ring map `A → C` and a property `P` of rings, the set of primes `p` of `A` such that `P (C ⊗[A] K)` holds for every field `K` over `A` with `ker (A → K) = p`. `Algebra.geometricallyReducedFibreLocus_eq_fibreLocus` identifies the geometrically reduced fibre locus with the case `P = IsReduced`.

## Main results

- `PrimeSpectrum.stacks_isConstructible_of_forall_exists_basicOpen`: for a Noetherian ring `R`, a subset `E` of `Spec R` is constructible if every prime `p` has some `f ∉ p` with `V(p) ∩ D(f)` either contained in `E` or disjoint from it. It applies the dichotomy criterion for constructibility in a Noetherian space, using `PrimeSpectrum.exists_zeroLocus_eq_of_isIrreducible` (every irreducible closed subset of a spectrum is `V(p)` for one of its points `p`).
- `Algebra.mem_fibreLocus_quotient_iff`: for `P` invariant under ring isomorphisms and an ideal `I` of `A`, a prime `q` of `A ⧸ I` is in the fibre locus of `(A ⧸ I) ⊗[A] C` over `A ⧸ I` if and only if its contraction to `A` is in the fibre locus of `C`; the fibres are compared by `Algebra.quotientTensorEquiv`.
- `Algebra.isConstructible_fibreLocus`: let `P` be invariant under ring isomorphisms, and assume (`hspread`) that for every Noetherian domain `D` and finite-type `D`-algebra `T` some `f ≠ 0` in `D` has `D(f)` contained in or disjoint from the fibre locus of `T`. Then the fibre locus of every finite-type algebra over a Noetherian ring is constructible. At a prime `p`, the hypothesis is applied to `A ⧸ p` and `(A ⧸ p) ⊗[A] C`, and the first criterion is used.
- `Algebra.isConstructible_geometricallyReducedFibreLocus`: the case `P = IsReduced`.

## Watch for

The constructibility results take the dichotomy `hspread` as a hypothesis.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.1.1 | `exists_zeroLocus_eq_of_isIrreducible` | partial |
| EGA | I 1.1.14 | `exists_zeroLocus_eq_of_isIrreducible` | partial |
| EGA | 0 9.2.3 | `stacks_isConstructible_of_forall_exists_basicOpen` | special case |
| SGA | 1 IV 6.1 | `stacks_isConstructible_of_forall_exists_basicOpen` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/ReducedLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `PrimeSpectrum.isConstructible_of_forall_exists_basicOpen` is `PrimeSpectrum.stacks_isConstructible_of_forall_exists_basicOpen` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
