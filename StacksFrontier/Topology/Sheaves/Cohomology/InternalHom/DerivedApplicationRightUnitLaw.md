# The right unit law of the application morphism

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedApplicationRightUnitLaw`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, with `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, the sheaf tensor product additive in each variable and the total tensor complexes existing. D(𝒪_X) carries the monoidal structure of Tag 0FPT, with unit 𝒪_X in degree 0; `derivedRightUnitorHom K` is its right unit constraint ρ_K : K ⊗^L 𝒪_X ⟶ K. Write ι_M : M ⟶ RSheafHom(𝒪_X, M) for the inverse of the collapse `derivedStructureSheafHomIso` (Tag 0A91) and app for the application morphism `derivedSheafHomCounit` (Tag 08J8).

## Main results

- `derivedStructureSheafHomIso_inv_whiskerRight_comp_derivedSheafHomCounit` (the right unit law (UR)): for every M, (ι_M ⊗ 1_{𝒪_X}) ≫ app_{𝒪_X,M} = ρ_M.
- `homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso`: for all A and M, RSheafHom(A, ι_M) followed by the currying isomorphism `derivedCurryIso` RSheafHom(A, RSheafHom(𝒪_X, M)) ≅ RSheafHom(A ⊗ 𝒪_X, M) (Tag 08J9) equals RSheafHom(ρ_A, M).
- `derivedRightUnitorHom_eq_comparison`: on the class of a K-flat complex A, ρ is the K-flat comparison `unitComparisonRightHom` (Tag 06YU) followed by the class of the collapse Tot(A ⊗ 𝒪_X[0]) ≅ A.
- `exactPairingDerivedDualOfCompositionLaw`: for a perfect K, `ExactPairing K K^∨` (K^∨ a left dual in the sense of Tag 0FFP), assuming only the composition law (C) at intermediate object 𝒪_X; (UR) discharges the second hypothesis of `exactPairingDerivedDualOfCompositionUnitLaws`.

## Proof

The coherence is first proved at representatives (`homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso_model`: A a K-flat complex, I a K-injective complex, 𝒪_X[0] K-flat as an argument), from its form with model comparisons, proved in an imported ringed-site file from the chain-level right unit law, by stripping the model comparisons with `derivedSheafHomComparison_comp_homMap_unitCollapse_right` and `tensorHomRepresentativeIso_unit_inv_right`. Both sides are natural in A and M (`derivedRightUnitorHom_naturality`, `derivedTensorMap_unit_right` and private lemmas), so K-flat and K-injective models of arbitrary objects give the general case. (UR) then follows by reading the coherence on degree-0 global hypercohomology (`homologyMap_homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso`, `derivedSheafHomCounit_right_unit_law_apply`) at the class of the identity of M, using both naturalities of the identification of Tag 08JA. `unitComparisonRightHom_eq` matches the one-sided comparison with the two-sided one; the local instance `monoidalCategoryStructComplexesRU` pins the monoidal structure on complexes.

## Watch for

The module docstring also lists a monoidal spelling of (UR) and the equation (E1) from (C) alone; neither is in the file. `exactPairingDerivedDualOfCompositionLaw` keeps (C) as a hypothesis. None of the results carries a Stacks tag.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationRightUnitLaw.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 23 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedRightUnitorHom_eq`, `Stacks.SheafOfModules.derivedStructureSheafHomIso_inv_whiskerRight_comp_derivedSheafHomCounit_monoidal`, `Stacks.SheafOfModules.derivedTensorDualToSheafHom_whiskerRight_comp_derivedSheafHomCounit_of_compositionLaw`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
