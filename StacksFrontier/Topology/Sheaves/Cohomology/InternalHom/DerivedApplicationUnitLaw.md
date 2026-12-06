# The unit law of the application morphism

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedApplicationUnitLaw`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, with `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, the sheaf tensor product additive in each variable and the total tensor complexes existing. D(𝒪_X) carries the monoidal structure of Tag 0FPT with unit 𝒪_X in degree 0; `derivedLeftUnitorHom K` is its left unit constraint λ_K : 𝒪_X ⊗^L K ⟶ K. A morphism y : 𝒪_X ⟶ RSheafHom(K, M) names a morphism K ⟶ M through the two identifications of Tag 08JA, H⁰(X, Z) ≅ Hom(𝒪_X, Z) (`derivedStructureSheafGlobalSectionsEquiv`) and H⁰(X, RSheafHom(K, M)) ≅ Hom(K, M) (`derivedSheafHomGlobalSectionsEquiv`).

## Main results

- `derivedSheafHomCounit_unit_law` (the unit law (UL)): for all K, M in D(𝒪_X) and every y as above, (y ⊗ 1_K) ≫ app = λ_K ≫ (the morphism K ⟶ M that y names under Tag 08JA), where app is the application morphism `derivedSheafHomCounit` of Tag 08J8. `derivedSheafHomCounit_unit_law_apply` is the same statement at a class x ∈ H⁰(X, RSheafHom(K, M)), and `derivedSheafHomCounit_unit_law_monoidal'` restates it with `y ▷ K`, `λ_ K` and the ringed-site form of the outer identification.
- `derivedStructureSheafHomIso_inv_comp_derivedCurryIso` (unit coherence of the currying isomorphism of Tag 08J9): for all K and M, the inverse of the collapse RSheafHom(𝒪_X, RSheafHom(K, M)) ≅ RSheafHom(K, M) followed by `derivedCurryIso` equals RSheafHom(λ_K, M). `derivedStructureSheafHomIso_inv_comp_derivedCurryIso_model` is the case K = Q(L) with L K-flat and M = Q(I) with I K-injective.
- `derivedLeftUnitorHom_eq_comparison`: on the class of a K-flat complex L, λ is the one-sided K-flat comparison `unitComparisonHom` (Tag 06YU) followed by the class of the collapse Tot(𝒪_X[0] ⊗ L) ≅ L. `unitComparisonHom_eq` identifies that comparison with the two-sided one.
- `derivedTensor_map_app_comp_derivedSheafHomCounit`: for any source A and y : A ⟶ RSheafHom(K, M), (y ⊗ 1_K) ≫ app is the transpose of y under the tensor-Hom bijection `derivedSheafHomTensorEquiv`.

## Proof

The coherence at representatives is obtained from its form with model comparisons, proved in an imported ringed-site file, by stripping the comparisons of Tag 0A97 (`derivedSheafHomComparison_comp_homMap_unitCollapse`, `tensorHomRepresentativeIso_unit_inv`). Both sides are natural (`derivedLeftUnitorHom_naturality`, `derivedSheafHomMap_unit_left`, `derivedTensorMap_unit_left` and private lemmas), and every object is isomorphic to the class of a K-flat and of a K-injective complex, which gives the general case. (UL) then follows by reading the coherence on degree-0 global hypercohomology (`homologyMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso`, `derivedStructureSheafGlobalSectionsEquiv_apply`) with the contravariant naturality of Tag 08JA. `hom_bifunctor_paste`, `map_op_app_comp`, `paste_cancel` and `transport_leg` are diagram chases over any category; local instances pin the monoidal structures on 𝒪_X-modules and on complexes.

## Watch for

The module docstring says that a monoidal spelling of (UL) below discharges hypotheses of other files; that spelling is not in the file, and the inner identification of `derivedSheafHomCounit_unit_law_monoidal'` is spelt differently from those hypotheses (the two agree by `rfl`). None of the results carries a Stacks tag.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationUnitLaw.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 32 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedLeftUnitorHom_eq`, `Stacks.SheafOfModules.derivedSheafHomCounit_unit_law_monoidal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
