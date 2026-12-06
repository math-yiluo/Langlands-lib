# Applying a composite is applying the factors in turn

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.CompositionApplicationLawGeneral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, under the same standing assumptions as the K-injective case (`HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, additivity of the sheaf tensor product in each variable, existence of the total tensor complexes). For objects K, L, M of D(𝒪_X), `CompositionApplicationLaw K L M` is the proposition

  (cmp ⊗ 1_K) ≫ ε_{K,M} = α ≫ (1 ⊗ ε_{K,L}) ≫ ε_{L,M},

with cmp the composition `derivedSheafHomComposition` (Tag 0A8V), ε the application `derivedSheafHomCounit` (Tag 08J8) and α the associator `derivedAssociatorHom`. `compositionApplicationLaw` proves it for all K, L, M: applying a composite is applying the two factors in turn.

The proof replaces K, L, M by K-injective models. `compositionApplicationLaw_model` is the law for classes of complexes P, J, I with J and I K-injective, from the imported file. `compositionApplicationLaw_of_iso_target`, `compositionApplicationLaw_of_iso_middle` and `compositionApplicationLaw_of_iso_source` carry the law along an isomorphism in each variable; they rest on private transport lemmas for an arbitrary bifunctor C ⥤ C ⥤ C and on the following naturality statements, proved here for D(𝒪_X):

- `derivedSheafHomCounit_naturality_target` and `derivedSheafHomCounit_dinaturality_source`: ε is natural in its target and dinatural in its source;
- `derivedSheafHomComposition_naturality_target'`, `derivedSheafHomComposition_dinaturality_middle'` and `derivedSheafHomComposition_naturality_source'`: cmp is natural in M and K and dinatural in L;
- `derivedAssociatorHom_naturality_first`, `derivedAssociatorHom_naturality_second` and `derivedAssociatorHom_naturality_third`: α is natural in each variable;
- `derivedSheafHomTensorEquiv_naturality_target`: the tensor-Hom bijection `derivedSheafHomTensorEquiv` (Tag 08DI) is natural in the target.

The module docstring lists the main result under a name the file does not contain; it is `compositionApplicationLaw`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/CompositionApplicationLawGeneral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
