# Trivializing sections of invertible sheaves

Module `StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An invertible module sheaf on a ringed space with local structure-sheaf stalks has a local basis of one section at every point. The same section gives a basis on all smaller opens by restriction.

- `Invertible.bijective_smul_of_notMem_maximalIdeal_smul_top` shows that for an invertible module M over a local ring R, any a outside 𝔪M gives a bijection R → M by scalar multiplication. Under the rank-one linear equivalence M ≃ₗ[R] R, which matches 𝔪M with 𝔪 (`mem_maximalIdeal_smul_top_iff`), the image of a is a unit.
- `exists_tensorPairing_eq_unitSection` takes a pairing isomorphism ψ : L ⊗ N ≅ 𝒪_X and a point x and finds sections a and b on a neighborhood W of x whose pairing is 1. The stalk pairing makes the stalk of L invertible, so a basis germ can be paired to 1. Representatives of the two germs have pairing 1 after shrinking.
- `bijective_smul_of_tensorPairing_eq_unitSection` shows that such an a gives a bijection 𝒪_X(V) → L(V) for every V ⊆ W. At each point of V the restricted pairing is 1, putting the germ of a outside 𝔪L, so the germ of a is a basis of the stalk (`bijective_smul_germ_of_tensorPairing_eq_unitSection`). Equality is checked on germs, and the inverse on sections pairs with the restriction of b, using that a pairing M ⊗ P ≃ R is linear in the first factor (`pairing_smul_tmul`).
- `exists_bijective_smul_of_isInvertible` gets N and the pairing from invertibility. `exists_nonempty_linearEquiv_of_isInvertible` packages the result as a linear equivalence on sections over each smaller open, and `Scheme.exists_nonempty_linearEquiv_of_isInvertible` supplies the scheme form.

These are sectionwise forms of the converse in Tag 0B8M. The ringed-space statements assume local stalks and a common universe for the carrier, rings and modules. The `of_isInvertible` results bind `Stacks.SheafOfModules.IsInvertible`, while the pairing lemmas take the isomorphism ψ directly; the proof uses invertibility of the stalk module directly.

Stacks Project, Tag 0B8M, Tag 0B8K and Tag 01CB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleTrivialization/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
