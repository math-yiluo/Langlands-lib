# Connected spectra of tensor products

Module `StacksFrontier.RingTheory.TensorProduct.Connected`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.TensorProduct.ConnectedSpectrum.solution`: over a separably closed field `k`, if two commutative `k`-algebras `R` and `S` have connected spectra, then the spectrum of `R ⊗[k] S` is connected. The same statement is the instance `Algebra.TensorProduct.connectedSpace_primeSpectrum`.

The proof uses that the spectrum of a nontrivial ring is connected exactly when its only idempotents are `0` and `1`. An idempotent of `R ⊗[k] S` comes from `R ⊗[k] S'` for a finitely generated subalgebra `S'` of `S`, whose spectrum is again connected, and `R ⊗[k] S' → R ⊗[k] S` is injective. For `S'` of finite type, the residue fields at maximal ideals are purely inseparable over `k`, so an idempotent reduces to `0` or `1` modulo each maximal ideal; the coordinate ideals of `x` and `x − 1` in a `k`-basis of `R` then split the maximal ideals, and since `S'` is Jacobson with connected spectrum one of them is nil, so `x` is `0` or `1`. `Stacks.TensorProduct.ConnectedSpectrum.eq_zero_or_one_of_injective` passes the absence of nontrivial idempotents along injective ring maps.

`Stacks.TensorProduct.IdempotentBijection.tensorProduct_map_injective`: over a field, the tensor product of two injective algebra maps is injective.

The module docstring also announces, for `S` geometrically connected, a bijection on idempotents and on connected components for `R → R ⊗[k] S`; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037R](https://stacks.math.columbia.edu/tag/037R) | `connectedSpace_primeSpectrum` | Connectedness of the spectra of two `k`-algebras over a separably closed field `k`   is inherited by the spectrum of their tensor product over `k`. Stated as an instance, with   `Spec` read as `PrimeSpectrum` and `connected` as `ConnectedSpace`, which includes   nonemptiness as the source's notion of a connected space does. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 X 9.7.2 | `connectedSpace_primeSpectrum` | affine case |
| SGA | 3 X 9.7.1 | `connectedSpace_primeSpectrum` | affine case, i = 1 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/TensorProduct/Connected.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 19 are kept. The 5 left out are not needed by the results for which the extract is made: `Algebra.TensorProduct.bijOn_isIdempotentElem_and_bijective_connectedComponentsMap`, `Stacks.TensorProduct.IdempotentBijection.bijOn_isIdempotentElem_of_isQuotientMap`, `Stacks.TensorProduct.IdempotentBijection.connectedSpace_primeSpectrum_tensorProduct`, `Stacks.TensorProduct.IdempotentBijection.isConnected_preimage_singleton`, `Stacks.TensorProduct.IdempotentBijection.solution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
