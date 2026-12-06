# Finite cohomology from a finite coproduct of resolving modules

Module `StacksFrontier.AlgebraicGeometry.CohomologyFinitenessCoproduct.RingBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Throughout, `A` is a commutative ring, `f : X ⟶ Spec A` a morphism of schemes, and the cohomology of a module `E` on `X` in degree `n : ℕ` is `(moduleGlobalSections X).rightDerived n` applied to `E`, made an `A`-module by restricting scalars along `(Scheme.ΓSpecIso A).inv ≫ f.appTop`, the map `A → Γ(X, 𝒪_X)`.

For a family `E : J → X.Modules` over a finite type `J` with `[HasBiproduct E]`, `nonempty_cohomology_ringBase_biproduct_linearEquiv` gives an `A`-linear isomorphism `Hⁿ(X, ⨁ E) ≃ₗ[A] ∀ j, Hⁿ(X, E j)`. The right derived functor (by the library instance `CategoryTheory.Functor.additive_rightDerived`) and restriction of scalars are additive, so both preserve finite biproducts, and `ModuleCat.biproductIsoPi` identifies the biproduct of `A`-modules with the product. The summands need not be equal. `moduleFinite_cohomology_ringBase_biproduct` and `moduleFinite_cohomology_ringBase_coproduct` deduce that `Hⁿ(X, ⨁ E)` and `Hⁿ(X, ∐ E)` are finite `A`-modules when every `Hⁿ(X, E j)` is. None of these results puts a hypothesis on `f` or `A`.

Let `T : ι → X.Modules` be a family of coherent modules (the root predicate `SheafOfModules.IsCoherent`) whose cohomology is `A`-finite in every degree. `exists_isCoherent_and_forall_moduleFinite_and_epi_of_epi_coproduct` shows: if some epimorphism `∐ j, T (d j) ⟶ G` exists, with `d : Fin r → ι`, then `G` is the target of an epimorphism from a coherent module whose cohomology is `A`-finite in every degree. Coherence of the coproduct comes from `SheafOfModules.isCoherent_biproduct` transported along `biproduct.isoCoproduct`.

`forall_moduleFinite_cohomology_ringBase_of_epi_coproduct` assumes in addition that `A` is Noetherian, `f` is proper, and every coherent `G` admits such an epimorphism (the indices `d j` may differ). It concludes that `Hⁿ(X, G)` is a finite `A`-module for every coherent `G` and every `n`, by feeding the previous result to `forall_moduleFinite_cohomology_ringBase_of_exists_epi`. This is the conclusion of Tag 02O6 over a Noetherian ring. The finiteness of the family's cohomology (Tag 01XT on projective space) and the existence of the epimorphisms (clause (1) of Tag 01YS) are hypotheses, not proved, and the file attaches no Stacks tag.

The module docstring also announces a version with the vanishing degree as a hypothesis, versions in the `rightDerivedPlus` indexing, the conclusion of Tag 02O5 over an affine Noetherian base, a witness that the hypotheses can be met, and the finite-type clause of Tag 0EX4; none of them is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CohomologyFinitenessCoproduct/RingBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 6 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_coproduct_family_of_forall_moduleFinite`, `AlgebraicGeometry.forall_isCoherent_rightDerivedPlus_of_epi_coproduct`, `AlgebraicGeometry.forall_isCoherent_rightDerived_of_epi_coproduct`, `AlgebraicGeometry.forall_moduleFinitePlus_cohomology_ringBase_of_epi_coproduct`, `AlgebraicGeometry.forall_moduleFinite_cohomology_ringBase_of_epi_coproduct_of_le`, `AlgebraicGeometry.isFiniteType_rightDerived_of_forall_epi_coproduct_ringBase`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
