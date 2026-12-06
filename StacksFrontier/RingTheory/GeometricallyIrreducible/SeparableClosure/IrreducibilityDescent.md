# Descent of spectral irreducibility in tensor products

Module `StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure.IrreducibilityDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file gives ways to transfer irreducibility of tensor-product spectra and criteria for tensor products with separable extensions to be fields.

## Irreducibility results

- `tensor_irreducible_of_fractionRing` descends irreducibility from the spectrum of `Frac(B) ⊗[k] L` to that of `B ⊗[k] L` for a domain `B` over a field `k` and a field extension `L/k`.
- `tensorField_irreducible_descent_of_algClosure` descends from `Ebar ⊗[k] L` to `E ⊗[k] L` for a tower of fields `k ⊆ E ⊆ Ebar` and an extension field `L/k`.
- `irreducibleSpace_baseChange_purelyInseparable` gives irreducible spectrum for `B ⊗[k] L` when `B` is a domain over `k` and `L/k` is purely inseparable.

The fraction-field map is localization at elements that remain nonzerodivisors by flatness, so it is injective and contracts the prime nilradical. The tower result uses surjectivity on spectra of faithfully flat base change. For a purely inseparable extension, an iterated Frobenius power of each tensor element comes from the domain, which makes the nilradical prime.

## Field criteria

`tensorSep_finite_isField'` makes `M ⊗[k] F` a field when `F/k` is finite separable and the relative separable closure of `k` in `M` is trivial. It uses a primitive element whose minimal polynomial remains irreducible over `M`. `perfectBase_algClosure_tensor_isField` makes `Ω ⊗[P] L'` a field when `P` is perfect, `Ω` is a separable algebraic extension that is algebraically closed, and the relative separable closure of `P` in `L'` is trivial. Each element lies in a finite separable stage, where a nonzero element has an inverse.

`algClosure_tensor_fg` concerns any extensions `Ω` and `L'` of a field `P`: if `L'/P` is finitely generated as a field and `Ω ⊗[P] L'` is a field, then `Ω ⊗[P] L'` is finitely generated as a field over `Ω`. The field property is not proved there but taken as the hypothesis `hF`.

The descent theorem accepts any field extension `Ebar/E` in the given tower. The purely inseparable theorem concerns the underlying spectrum and allows nilpotents in the tensor product.

## References

The purely inseparable step is related to Stacks Project Tag 05K7 and Tag 0BR8.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.4.1 | `tensorField_irreducible_descent_of_algClosure` | special case |
| EGA | IV 4.3.2 | `irreducibleSpace_baseChange_purelyInseparable` | special case |
| EGA | IV 4.3.4 | `irreducibleSpace_baseChange_purelyInseparable` | purely inseparable L/k |
| EGA | IV 4.3.6 | `perfectBase_algClosure_tensor_isField` | special case |
| EGA | IV 6.7.4.1 | `perfectBase_algClosure_tensor_isField` | special case |
| EGA | IV 4.3.2 | `tensorSep_finite_isField'` | special case |
| EGA | IV 4.3.7 | `tensorSep_finite_isField'` | special case |
| EGA | IV 6.7.4.1 | `tensorSep_finite_isField'` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/IrreducibilityDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
