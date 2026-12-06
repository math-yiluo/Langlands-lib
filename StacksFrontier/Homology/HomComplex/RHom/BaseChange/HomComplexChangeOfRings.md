# Change of rings on K-flat and K-injective Hom models

Module `StacksFrontier.Homology.HomComplex.RHom.BaseChange.HomComplexChangeOfRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `scalarEquivalence R` is the equivalence D(R) ≌ D(ULift R) of derived categories of modules in the universe `max u v`, induced by restriction of scalars along `ULift.ringEquiv`. `ScalarTransportedInternalHom.hom R` is the derived internal Hom in that independently chosen module universe: transport to `ULift R`, apply the fixed bifunctor `derivedHomAdjunction`, transport back. `Model.homComplexIso` identifies the derived internal Hom of the model construction with the Hom complex when the target is K-injective.
- For `f : R →+* A`, complexes `K` over `R`, `J` over `A`, `I` over `R` and a map q : J|_R ⟶ I, `homComplexChangeOfRingsMap` is the map Hom•_A(K ⊗ A, J)|_R ⟶ Hom•_R(K, I): the scalar adjunction on Hom complexes followed by postcomposition with `q`. `homComplexChangeOfRingsMap_f_apply` gives it on a homogeneous cochain z as the adjunction transpose of each component followed by `q`.
- `isIso_extendScalarsCounit_app_of_kFlat`: if `α : Q ⋙ L ⟶ extendScalarsLarge f ⋙ Q` exhibits `L` as a left derived functor of extension of scalars, then `α.app K` is an isomorphism for every K-flat `K` (`StacksKFlat`). The proof compares `L` with the derived tensor change of rings, which is known to be computed by K-flat complexes.
- `quasiIso_homComplexChangeOfRingsMap_of_kFlat`: if `K` is K-flat, `J` and `I` are K-injective and `q` is a quasi-isomorphism, then `homComplexChangeOfRingsMap f K J I q` is a quasi-isomorphism, for any left derived extension functor given with its comparison.

The proof identifies, degreewise, the cohomology of each Hom complex with morphisms in the derived category into the shifted target (bijective because the targets are K-injective). Under these identifications the map on cohomology becomes the derived extension–restriction adjunction bijection, normalized by its unit, followed by the isomorphism induced by `q`; the previous result supplies the invertibility of the comparison at `K`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/RHom/BaseChange/HomComplexChangeOfRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 30 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.DerivedHom.BaseChange.homComplexExtendRestrictScalarsMap_bijective`, `Stacks.DerivedHom.BaseChange.homComplexExtendRestrictScalarsNatIso`, `Stacks.DerivedHom.BaseChange.homComplexRestrictScalarsMap_naturality`, `Stacks.DerivedHom.BaseChange.instIsLeftAdjointModuleCatRestrictScalars_stacksFrontier`, `Stacks.DerivedHom.BaseChange.instIsRightAdjointModuleCatRestrictScalars_stacksFrontier`, `Stacks.DerivedHom.BaseChange.isIso_homComplexExtendRestrictScalarsMap`, `Stacks.DerivedHom.ScalarTransportedInternalHom.instAdditiveDerivedCategoryModuleCatULiftFunctorScalarEquivalence`, `Stacks.DerivedHom.ScalarTransportedInternalHom.instAdditiveDerivedCategoryModuleCatULiftInverseScalarEquivalence`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
