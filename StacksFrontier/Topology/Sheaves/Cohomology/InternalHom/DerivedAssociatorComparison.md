# The associativity constraint of the derived category on K-flat complexes

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedAssociatorComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, with `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, the sheaf tensor product additive in each variable and the total tensor complexes existing. The file computes the associativity constraint of the monoidal structure `derivedMonoidalStructure` of Tag 0FPT on D(𝒪_X) on classes of K-flat complexes.

## Main definitions and results

- `derivedTensorComparisonHom K L hK hL`: for K-flat complexes K and L (`KFlat Rc K`, `KFlat Rc L`), the K-flat comparison Q(K) ⊗^L Q(L) ⟶ Q(K ⊗ L) of Tag 06YU, the hom of an isomorphism, with K ⊗ L the total tensor complex.
- `reseatIso_comp_derivedTensorComparisonHom`: the re-seating isomorphism `reseatIso (derivedTensorMonoidalIso Rc)` at (Q(K), Q(L)), followed by this comparison, is the tensorator `derivedTensorIso` of the monoidal structure `DerivedMonoidal.derivedMonoidal` coming from the K-flat localization.
- `complexAssociatorHomSpace K L M`: the class Q(α) : Q((K ⊗ L) ⊗ M) ⟶ Q(K ⊗ (L ⊗ M)) of the associator of total tensor complexes.
- `derivedAssociatorHom`, `derivedWhiskerRight`, `derivedWhiskerLeft`: the associator α and the two whiskerings of `derivedMonoidalStructure`, written with the derived tensor bifunctor `derivedTensor` (the whiskerings are its action in the first and in the second variable).
- `DerivedAssociatorComparison K L M hK hL hM`: the proposition that, writing c for the comparison,
  (c_{K,L} ▷ Q(M)) ≫ c_{K⊗L,M} ≫ Q(α_{K,L,M}) = α_{Q(K),Q(L),Q(M)} ≫ (Q(K) ◁ c_{L,M}) ≫ c_{K,L⊗M}.
- `derivedAssociator_comparison`: this equation holds for all K-flat complexes K, L, M.

The proof applies the general lemma `reseat_associator_comp_of_eq` to the re-seating isomorphism, with the four instances of `reseatIso_comp_derivedTensorComparisonHom` and the associativity of the tensorator of the K-flat localization (`associator_derivedTensorIso`).

## Watch for

The comparison is taken from the datum `derivedTensorAsSiteDatum`, and the tensor products of K-flat complexes are K-flat by `kFlat_tensor_complexes`. The local instances (`monoidalCategoryModAC`, `monoidalPreadditiveModAC`, `symmetricCategoryModAC`, `monoidalClosedModAC`, `monoidalCategoryStructComplexesAC`) only supply the monoidal structures on 𝒪_X-modules and on complexes at the spellings the statements use.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedAssociatorComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedAssociatorHom_eq`, `Stacks.SheafOfModules.derivedWhiskerLeft_eq`, `Stacks.SheafOfModules.derivedWhiskerRight_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
