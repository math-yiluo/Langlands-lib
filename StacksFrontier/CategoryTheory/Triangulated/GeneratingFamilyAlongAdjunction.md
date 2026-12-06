# Transport of a generating family along an adjunction

Module `StacksFrontier.CategoryTheory.Triangulated.GeneratingFamilyAlongAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` and `B` be categories with zero morphisms and countable coproducts, and let `Λ : B ⥤ A` be left adjoint to `Ψ`, where `Ψ` preserves zero morphisms and countable coproducts and reflects zero objects, and `Λ` preserves countable coproducts. By `exists_generating_family_of_adjunction`, if a family `E : ι → B` has (1) a nonzero map from some `E i` to every nonzero object and (2) every map from an `E i` into a countable coproduct `∐ L` factoring as `γ ≫ Sigma.map β` with `γ : E i ⟶ ∐ₙ E (j n)` and `β n : E (j n) ⟶ L n`, then `fun i ↦ Λ.obj (E i)` has both properties in `A`. Nothing triangulated is used.

For (1), a nonzero `K` has `Ψ(K)` nonzero, so some `f : E i ⟶ Ψ(K)` is nonzero, and its transpose `Λ(E i) ⟶ K` is nonzero because `Ψ` preserves zero morphisms. For (2), one factors the transpose of the given map in `B` and compares the two coproducts by the comparison maps of `Λ` and `Ψ`, which are invertible.

`exists_generating_family_of_equivalence` is the case of an equivalence `e : B ≌ A` whose functor and inverse preserve zero morphisms; there the side conditions on the right adjoint hold automatically.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/GeneratingFamilyAlongAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
