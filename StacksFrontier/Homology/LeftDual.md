# Exact dual pairings of cochain complexes

Module `StacksFrontier.Homology.LeftDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring; complexes are objects of the monoidal category `CochainComplex (ModuleCat R) ℤ`.

## Main definitions and results

- `IsLinearDualPairing R M N p`: for an exact pairing `p` of `M` and `N`, the coevaluation in degree 0 is a finite sum of components `η n : R ⟶ M^n ⊗ N^{-n}`; on each summand `N^{-n} ⊗ M^n` the evaluation is a map `ε n`; each `(η n, ε n)` is an exact pairing of modules; there are isomorphisms `e n : Hom_R(M^n, R) ≃ N^{-n}` carrying `ε n` to evaluation; and the differential of `N` in degree `n` is `-(-1)^n` times the transpose of `d_M : M^{-(n+1)} → M^{-n}` under these isomorphisms.
- `signedDual M`: the complex with `n`-th term `Hom_R(M^{-n}, R)` and differential `-(-1)^n` times the transpose of the differential of `M`; `signedDual_d_apply` gives this formula on elements.
- `exactPairing_iff_bounded_finiteProjective` (Stacks 0FNK): for every exact pairing `p` of `M` and `N`, both complexes are strictly bounded above and below, all their terms are finite projective, and `IsLinearDualPairing R M N p` holds. Conversely, every strictly bounded `M` with finite projective terms has a strictly bounded `N` and an exact pairing `p` with `IsLinearDualPairing R M N p`; the proof takes `N = signedDual M`, the statement asserts only existence.
- `tensorHomAdjunction M`: the adjunction `tensorRight M ⊣ Hom^•(M, -)` given by the transpose bijection of Stacks 0A5Y.
- `tensorLeftDualIsoHomComplex` (Stacks 0FNL): for an exact pairing of `M` and `N` there are isomorphisms `K ⊗ N ≅ Hom^•(M, K)`, natural in `K`, sending `x ⊗ y` with `x ∈ K^p`, `y ∈ N^q` to the map `m ↦ ε(y ⊗ m) • x` on `M^{-q}`, with no sign.

The coevaluation in degree 0 meets only finitely many summands, and the triangle identities show that the terms of `M` outside that support, and of `N` outside its negative, are zero; this gives the bounds. The triangle identities restricted to homogeneous summands make each `(η n, ε n)` an exact pairing of modules, whence finite projective terms and the signed transpose. For the converse, coevaluation and evaluation of `signedDual M` are assembled from the homogeneous linear-dual pairings and the triangle identities are checked summand by summand. The isomorphism of 0FNL comes from uniqueness of right adjoints: `- ⊗ N` and `Hom^•(M, -)` are both right adjoint to `- ⊗ M`.

## Watch for

- The classification is stated for a chosen pairing `p`, since `ExactPairing` is a structure, not a `Prop`.
- The module docstring also announces that `signedDual` reflects the bounds of the original complex; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FNK](https://stacks.math.columbia.edu/tag/0FNK) | `exactPairing_iff_bounded_finiteProjective` |  |
| [0FNL](https://stacks.math.columbia.edu/tag/0FNL) | `tensorLeftDualIsoHomComplex` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Dualite 2.1 | `signedDual` |  |
| SGA | 5 X 3.7 | `signedDual` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/LeftDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 69 declarations of the source file 67 are kept. The 2 left out are not needed by the results for which the extract is made: `CochainComplex.LeftDual.signedDual_bounded`, `CochainComplex.LeftDual.signedDual_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
