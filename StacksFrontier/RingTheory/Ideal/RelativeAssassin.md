# Comparing candidate relative associated-prime sets

Module `StacksFrontier.RingTheory.Ideal.RelativeAssassin`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a ring map and N an S-module with compatible R-action. For a prime 𝔮 of S with contraction 𝔭, `Module.relativeAssassin_comparison` (proved as `Stacks.AssociatedPrimes.RelativeAssassin.solution`) compares six sets of primes of S, each given by a hypothesis that defines it: A, the 𝔮 associated to `N ⊗[R] κ(𝔭)`; A′, the contractions of the primes associated to `(S ⊗[R] κ(𝔭)) ⊗[S] N` over the fibre ring; `A_fin`, the 𝔮 associated to `N ⧸ 𝔭N`; `A′_fin`, the same for some prime 𝔭′ of R in place of 𝔭; B and `B_fin`, the 𝔮 associated to `N ⊗[R] M` for some R-module M, respectively some finite M, in the universe `max u v`.

It proves `A = A′`; the inclusions `A_fin ⊆ A`, `B_fin ⊆ B`, `A_fin ⊆ A′_fin ⊆ B_fin` and `A ⊆ B`; `A = A_fin` and `B = B_fin` when S is Noetherian; `A = A_fin = A′_fin` and `B = B_fin` when N is flat over R; and the equality of all six sets when moreover R is Noetherian. Associated primes are Mathlib's `associatedPrimes`, the primes equal to the radical of the annihilator of an element.

The module docstring also announces a version with associated primes read as annihilators of elements; the file does not contain it.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 12.1.1.1 | `isSMulRegular_tensor_quotient_of_flat` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/RelativeAssassin.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 55 declarations of the source file 43 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
