# Scalar-extension comparison for the canonical derived tensors

Module `StacksFrontier.Homology.Tor.DerivedObjectProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : R →+* A` be a homomorphism of commutative rings in one universe `u`, with the standard derived categories. The file holds one definition.

- `RingTheory.TorProducts.derivedTensorBaseChangeIso f D K L`: for a total derived extension of scalars `D` along f and `K, L ∈ D(R)`, the isomorphism `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A` in `D(A)`, for the canonical derived tensor products of R and of A. It is the component at `(K, L)` of the natural isomorphism of `CochainComplex.DerivedTensor.derivedExtensionScalarsTensorIso`.

The module docstring announces Tor of a derived object along f and products on it; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [068G](https://stacks.math.columbia.edu/tag/068G) | `RingTheory.TorProducts.cohomologyTensorProduct` | Equation 15.64.0.1: the pairing `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗ᴸ L)` sending the   classes of cocycles `k, l` to the class of `k ⊗ l`. |
| [068G](https://stacks.math.columbia.edu/tag/068G) | `CochainComplex.DerivedTensor.derivedExtensionScalarsTensorIso` | Equation 15.64.0.2: the canonical identification   `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) = (K ⊗ᴸ_R L) ⊗ᴸ_R A` in `D(A)`. |
| [068G](https://stacks.math.columbia.edu/tag/068G) | `RingTheory.TorProducts.torProduct` | Equation 15.64.0.3: the products   `Torᴿₙ(M, A) ⊗[A] Torᴿₘ(N, A) ⟶ Torᴿₙ₊ₘ(M ⊗_R N, A)` for `R`-modules `M` and `N`. |
| [068G](https://stacks.math.columbia.edu/tag/068G) | `GradedTor.existsUnique_algebra` | The `A`-algebra structure on `Torᴿ_⋆(B, A)` for an `R`-algebra `B`, whose   multiplication is the product of Equation 15.64.0.3 followed by the map induced by the   multiplication `B ⊗_R B → B`. |
| [068G](https://stacks.math.columbia.edu/tag/068G) | `GradedTor.canonical_mul_ofNat` | The multiplication of the `A`-algebra `Torᴿ_⋆(B, A)` is the product of   Equation 15.64.0.3 followed by the map induced by multiplication on `B`. |
| [068G](https://stacks.math.columbia.edu/tag/068G) | `GradedTor.torPieceMap_isAlgebraHom` | Lemma 15.64.1: for an `R`-algebra map `B → C` the induced map   `Torᴿ_⋆(B, A) ⟶ Torᴿ_⋆(C, A)` is a homomorphism of `A`-algebras. The source omits the proof. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedObjectProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `RingTheory.TorProducts.derivedTensorBaseChangeProduct`, `RingTheory.TorProducts.derivedTor`, `RingTheory.TorProducts.derivedTorProduct`, `RingTheory.TorProducts.derivedTorProduct_eq`, `RingTheory.TorProducts.derivedTorSumIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
