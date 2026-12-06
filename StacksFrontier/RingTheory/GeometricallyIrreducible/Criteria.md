# Tests for geometric irreducibility over a field

Module `StacksFrontier.RingTheory.GeometricallyIrreducible.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative algebra over a field, irreducibility after one separable or algebraic closure determines irreducibility after every field extension. The file also gives the resulting criterion over a separably closed field.

## Main results

`AlgebraicGeometry.geometricallyIrreducible_tfae` takes a field `k`, a commutative `k`-algebra `R`, a separable closure `ksep` and an algebraic closure `kbar` of `k`. It proves that the following are equivalent.

1. The spectrum of `R ⊗[k] K` is irreducible for every extension field `K`.
2. The spectrum is irreducible for every finite separable extension.
3. The spectrum is irreducible for `K = ksep`.
4. The spectrum is irreducible for `K = kbar`.
5. The structure morphism `Spec R ⟶ Spec k` is geometrically irreducible.

`Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum` specializes this to a separably closed field `k`, over which geometric irreducibility of `R` is equivalent to irreducibility of `PrimeSpectrum R`.

The proof translates irreducibility into primality of the nilradical. Finite subextensions capture pairs of elements in the tensor product with a separable closure, and nilradicals contract along injective ring maps. To reach an arbitrary extension, the proof embeds it and the separable closure in a common field, applies the tensor-product criterion over the separably closed field via `geomPure_baseChange_irreducible`, and contracts again. The separably closed specialization uses `k` as its own separable closure. The public lemmas `Stacks.Irreducibility.SeparableCriteria.nilradical_eq_comap_of_injective`, `isPrime_nilradical_of_injective` and `injective_tensorProduct_map_id` (in the same namespace) record that the nilradical contracts along an injective ring map, so that a prime nilradical descends, and that `R ⊗[k] E → R ⊗[k] L` is injective for an injective `E →ₐ[k] L`; `Stacks.Irreducibility.SeparableCriteria.solution` and `Stacks.Irreducibility.SepClosedField.solution` are the two main results under other names.

All types in the public equivalences, including the quantified test fields, share one universe. Irreducibility includes nonemptiness. The ascent to arbitrary extensions uses only separable closedness of the chosen test field, while the displayed list specifies actual closures.

## References

The proof uses Stacks Project Tag 037L and the prime-nilradical form of Tag 00I7.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037K](https://stacks.math.columbia.edu/tag/037K) | `AlgebraicGeometry.geometricallyIrreducible_tfae` |  |
| [037M](https://stacks.math.columbia.edu/tag/037M) | `Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.1.1 | `nilradical_eq_comap` | special case |
| EGA | IV 4.3.3 | `isPrime_nilradical_tensorProduct_of_isSepClosed_extension` | forward implication |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIrreducible/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
