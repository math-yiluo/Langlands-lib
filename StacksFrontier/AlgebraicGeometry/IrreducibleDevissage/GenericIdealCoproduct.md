# Embedding a finite sum of a coherent ideal generically

Module `StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.GenericIdealCoproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Z be a Noetherian integral scheme with generic point ξ and G a coherent module on Z. Suppose that G is free of rank r on an open U containing ξ, given as an isomorphism, after restriction along `U.ι`, from the free module on `ULift (Fin r)`; that this free module is coherent; and that it is identified with the coproduct of r copies of 𝒪_Z. Then `exists_idealCoproduct_mono_isIso_of_free` gives a coherent ideal sheaf I ⊆ 𝒪_Z and a monomorphism β from the coproduct of r copies of I to G whose restriction to U is an isomorphism. This is the case Z = X of Tag 01YE.

The ideal I is the n-th power of the ideal sheaf J of the closed complement of U, acting on 𝒪_Z. For n large the isomorphism over U extends to a morphism out of J^n 𝒪_Z^{⊕ r} (Tag 01YB), and the r copies of I map into J^n 𝒪_Z^{⊕ r}. All these maps are isomorphisms over U, where J is the unit ideal, since a functor preserving coproducts carries a coproduct of morphisms with invertible images to an invertible morphism. Injectivity uses integrality: restriction of functions to a nonempty open is injective, so a morphism into 𝒪_Z is determined by its sections over the opens inside U, an open missing ξ being empty. A finite coproduct being a finite product, the same holds for morphisms into the coproduct of copies of I, so β, invertible over U, is a monomorphism.

`exists_idealCoproduct_mono_isIso_near_genericPoint` drops the freeness hypotheses, as G is free near ξ by `exists_isIso_restrictFunctor_free_near_genericPoint`: it gives r, a coherent I, a monomorphism β and an open V containing ξ over which β is an isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/GenericIdealCoproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
