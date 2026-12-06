# Left duals of modules and finite projectivity

Module `StacksFrontier.Algebra.Category.ModuleCat.LeftDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

Let `R` be a commutative ring and `M,N` be `R`-modules. `ModuleCat.LeftDual.IsModuleDualPairing` states the two triangle identities for a coevaluation tensor `t ∈ M ⊗ᵣ N` and the curried evaluation `ε : N → M*`, where `M* = Homᵣ(M,R)`. The map `ModuleCat.LeftDual.coevaluationContraction` sends a functional `λ` to `(λ ⊗ 1)(t)`, using `R ⊗ᵣ N ≃ N`.

`ModuleCat.LeftDual.finite_projective_and_linearDual_equiv_of_isModuleDualPairing` proves that both modules are finitely generated projective and that contraction is a linear isomorphism `M* ≃ N`, inverse to `ε`. The first triangle puts the identity of `M` in the image of `M* ⊗ᵣ M → Endᵣ(M)`; it yields finite projectivity and one inverse identity, while the other triangle gives the other inverse identity. The dual of a finite projective module is finite projective, and the proof transfers these properties to `N` using the isomorphism and the split maps.

Given a categorical `ExactPairing` of `M` with left dual `N`, `ModuleCat.LeftDual.finite_projective_and_linearDual_equiv_of_exactPairing` reads those same identities from the categorical triangles. The isomorphism is `ModuleCat.LeftDual.linearDualToLeftDual`, contraction with the coevaluation evaluated at `1`, and the evaluation sends `n ⊗ m` to the value at `m` of the functional corresponding to `n`.

Conversely, for finite projective `M`, `ModuleCat.LeftDual.identityTensor` is the inverse image of `id_M` under `M* ⊗ᵣ M ≃ Endᵣ(M)`. `ModuleCat.LeftDual.isModuleDualPairing_of_finite_projective` shows that the identity tensor with its factors swapped, as coevaluation, and the identity of `M*`, as curried evaluation, satisfy both triangle identities: the identity tensor maps to `id_M`, and contracting it with a functional returns that functional. `ModuleCat.LeftDual.exactPairingOfIsModuleDualPairing` turns any pairing satisfying the triangle identities into an `ExactPairing` in `ModuleCat R`, and `ModuleCat.LeftDual.finiteProjectiveExactPairing` is the resulting exact pairing of `M` with `M*`, whose evaluation sends `f ⊗ m` to `f(m)`.

## Watch for

The module-level criterion permits independent universes for the ring and the two modules; the categorical exact pairing uses Mathlib’s common-universe monoidal category of modules.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FNJ](https://stacks.math.columbia.edu/tag/0FNJ) | `finite_projective_and_linearDual_equiv_of_exactPairing` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 IIIB 5.0 | `finiteProjectiveExactPairing` | special case |
| SGA | 5 IIIB 5.0 | `finiteProjectiveExactPairing_evaluation` | special case |
| SGA | 5 IIIB 5.0 | `finiteProjectiveExactPairing_evaluation_hom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/LeftDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 24 are kept. The 2 left out are not needed by the results for which the extract is made: `ModuleCat.LeftDual.finiteProjectiveExactPairing_coevaluation_one`, `ModuleCat.LeftDual.finiteProjectiveExactPairing_linearDualToLeftDual`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
