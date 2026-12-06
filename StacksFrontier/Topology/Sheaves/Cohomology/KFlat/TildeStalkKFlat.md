# Stalks of associated sheaves on Spec R and K-flatness

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.TildeStalkKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring, x a point of Spec R, and M̃ the sheaf of 𝒪_{Spec R}-modules associated to an R-module M (Mathlib's `tilde`). The file identifies the stalk of M̃ at x with the base change 𝒪_{Spec R,x} ⊗_R M, naturally in M, and deduces that sheafifying a K-flat complex of R-modules degreewise gives a K-flat complex.

## Main definitions and results

- `Stacks.TildeStalk.specStalkRingHom` is the germ map R → 𝒪_{Spec R,x}: the inverse of the global sections isomorphism R ≅ Γ(Spec R, 𝒪) followed by the germ at x. `tildeStalkBaseChange` is extension of scalars along it, M ↦ 𝒪_{Spec R,x} ⊗_R M, with `tildeStalkBaseChangeAdjunction` making it left adjoint to restriction of scalars; `tildeStalkBaseChange_additive` shows it is additive. `specStalkFunctor` is the stalk functor at x on (Spec R)-modules, and `specStalkFunctor_additive` its additivity.
- `specSkyscraperSectionsObjIso` and `specSkyscraperSectionsIso`: the global sections of the skyscraper sheaf at x with value N are N with scalars restricted along the germ map, naturally in N.
- `tildeStalkAdjunction`: M ↦ (M̃)ₓ is left adjoint to N ↦ Γ(Spec R, skyscraper at x of N), as a composite of the adjunction of `tilde` with the stalk–skyscraper adjunction.
- `tildeStalkFunctorIso` (Tag 01HV): the functor M ↦ (M̃)ₓ is isomorphic to M ↦ 𝒪_{Spec R,x} ⊗_R M. Both are left adjoints and their right adjoints are isomorphic by `specSkyscraperSectionsIso`, so the isomorphism is uniqueness of left adjoints; nothing about the sections of M̃ is computed. `tildeStalkComplexIso` is the same identification degreewise for a complex of R-modules.
- `kFlatStalkwise_tilde`: if K is a K-flat complex of R-modules (`CochainComplex.StacksKFlat`, Tag 06XZ), the stalk complex of the degreewise associated sheaf K̃ at every point is K-flat over the stalk ring, because it is a base change of K and extension of scalars preserves K-flatness (Tag 06Y1).
- `kFlatComplex_tilde`: K̃ is then a K-flat complex of 𝒪_{Spec R}-modules (`KFlatComplex`), by the stalk criterion `stalkCriterion` (Tag 06YB). `kFlatTilde` restates this for all K at once; its docstring presents it as an input of part (2) of Tag 08DW.

## Watch for

No declaration carries a Stacks tag attribute; the tags above are those of the docstrings, which also cite 01HR and 0098. The stalk ring is the stalk of the structure sheaf taken in rings, made commutative locally where extension of scalars needs it; `specStalkFunctor` equals Mathlib's stalk functor by definition and exists so that additivity of the composite with `tilde` is found.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TildeStalkKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
