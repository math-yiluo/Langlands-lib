# Associated primes of tensor products computed on fibres

Module `StacksFrontier.RingTheory.Ideal.AssociatedPrime.FlatTensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a ring map, M an R-module and N an S-module that is flat over R. For a prime 𝔭 of R, the fibre module `(S ⊗[R] κ(𝔭)) ⊗[S] N` over the fibre ring `S ⊗[R] κ(𝔭)` has associated primes, and their contractions to S form a set of primes of S.

`associatedPrimes.tensorProduct_of_flat_fiberRing` (proved as `Stacks.AssociatedPrimes.FibreRings.solution`) has two parts:

- the union of these sets, over the primes 𝔭 that equal the annihilator of an element of M, is contained in the associated primes of `N ⊗[R] M` over S;
- if R is Noetherian, the associated primes of `N ⊗[R] M` equal the union over 𝔭 in `associatedPrimes R M`.

Associated primes are Mathlib's `associatedPrimes`, the primes that are the radical of the annihilator of an element. The proof identifies the fibre-ring description with the one through the modules `N ⧸ 𝔭N` and, for Noetherian R, with the one through `N ⊗[R] X` for finite X, by the comparison of relative assassins; it tensors the injection `R ⧸ 𝔭 → M` with N, and reduces to finitely generated submodules of M. `Stacks.AssociatedPrimes.FibreRings.comap_comap_algebraMap_fibre` records that a prime of the fibre ring over 𝔭 contracts to 𝔭 in R.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 3.1.10.1 | `comap_mem_associatedPrimes` | Contraction inclusion |
| EGA | IV 3.3.1 | `associatedPrimes.tensorProduct_of_flat_fiberRing` | affine case |
| EGA | IV 3.3.6 | `associatedPrimes.tensorProduct_of_flat_fiberRing` | affine case, X = S |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/AssociatedPrime/FlatTensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
