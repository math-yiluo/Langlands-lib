# Reducedness ascends along flat maps with reduced fibres

Module `StacksFrontier.RingTheory.Flat.ReducedFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat map R → S of Noetherian commutative rings, `isReduced_of_flat_of_isReduced_fiber` (equal to `Stacks.Flatness.ReducedFibreAscent.solution`) proves that S is reduced if R and every fibre ring `p.Fiber S` = κ(p) ⊗_R S are reduced. The fibre condition is ordinary reducedness, not geometric reducedness.

The other results, in the namespace `Stacks.Flatness.ReducedFibreAscent`:

- `isReduced_left_of_tensor`: if `A` is flat over `R`, `R → T` is injective and `A ⊗[R] T` is reduced, then `A` is reduced.
- `isReduced_tensorProduct_pi`: for a finite family `B i`, if every `A ⊗[R] B i` is reduced, so is `A ⊗[R] (∀ i, B i)`.
- `isReduced_of_flat_of_forall_isReduced_fiber`: a flat `R`-algebra `S` is reduced if its fibre rings at a finite family of primes with zero intersection are reduced; no Noetherian hypothesis.
- `eq_zero_of_forall_mem_minimalPrimes`: in a reduced ring, an element in every minimal prime is zero.

The general result embeds R in the product of the residue fields of the primes, uses that `S ⊗[R]` of that product is the product of the fibre rings, and applies `isReduced_left_of_tensor`. The main theorem applies it to the finitely many minimal primes of R, whose intersection is zero by the last lemma.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C21](https://stacks.math.columbia.edu/tag/0C21) | `isReduced_of_flat_of_isReduced_fiber` | The ring map is an `Algebra R S` instance with `Module.Flat R S`, and the fibre ring `S ⊗_R κ(𝔭)` is Mathlib's `Ideal.Fiber 𝔭 S`, as in the statements of Tags 0339 and 033A. Reducedness is Mathlib's `IsReduced`, and the fibre hypothesis is reducedness, not geometric reducedness, so this is not an affine instance of Mathlib's `AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 3.3.5 | `isReduced_of_flat_of_isReduced_fiber` | affine case |
| EGA | IV 11.3.13 | `isReduced_of_flat_of_isReduced_fiber` | (ii) reduced, Noetherian |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ReducedFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
