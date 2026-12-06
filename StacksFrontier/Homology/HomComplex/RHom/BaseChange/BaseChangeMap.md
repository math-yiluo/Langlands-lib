# The canonical derived-Hom base-change map

Module `StacksFrontier.Homology.HomComplex.RHom.BaseChange.BaseChangeMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : R →+* A` be a map of commutative rings, with modules in the common universe `max uR uA uM`, and let `F : D(R) ⥤ D(A)` be any left derived functor of extension of scalars, given with its comparison (`F.IsLeftDerivedFunctor`). Write RHom for the scalar-transported derived internal Hom `ScalarTransportedInternalHom.hom`.

- `derivedHomBaseChangeMate` is the natural transformation RHom_R(K, M) ⟶ RHom_A(F K, F M), with the result viewed over `R` by restriction of scalars: apply RHom_R(K, −) to the unit of the derived extension–restriction adjunction `derivedExtensionScalarsAdjunction`, then the change-of-rings isomorphism `derivedHomRestrictScalarsNatIso`.
- `derivedHomBaseChange` (Stacks 0E1V, 0E1X) is the base-change map F(RHom_R(K, M)) ⟶ RHom_A(F K, F M), the transpose of the mate under that adjunction.
- `derivedHomRestrictScalarsNatIso_hom_app` writes the components of the change-of-rings isomorphism, by `rfl`, as the composite of the scalar transport to the `ULift` rings, the model comparison `modelRestrictScalarsNatIso`, the comparison of derived extensions of scalars, and the inverse scalar-restriction isomorphism.

The file also has `moduleUniverseEquiv` (restriction of scalars along `ULift.ringEquiv`), the derived tensor functors `canonTensorMod` and `canonTensorObj`, and private helpers: transport of finiteness, perfectness and pseudo-coherence along ring equivalences, the behaviour of exact functors on bounds and isomorphisms in the derived category, the Tor amplitude of a flat module in one degree, and naturality of the chain-level tensor–Hom equivalence.

## Watch for

- Nothing here says that the base-change map is invertible.
- The module docstring also announces an internal-Hom comparison for lax monoidal functors, a characterization of the map by its mate, its naturality and a chain-level tensor–Hom adjunction; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0E1V](https://stacks.math.columbia.edu/tag/0E1V) | `derivedHomBaseChange` | the derived base-change map for derived hom |
| [0E1X](https://stacks.math.columbia.edu/tag/0E1X) | `derivedHomBaseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/RHom/BaseChange/BaseChangeMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 18 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.DerivedHom.BaseChangeIso.DiagonalModel.chainTensorHomAdjunction`, `Stacks.DerivedHom.BaseChangeIso.Phiv_v_apply`, `Stacks.DerivedHom.BaseChangeIso.curryIso_zero_apply`, `Stacks.DerivedHom.ExtensionOfScalars.derivedHomBaseChangeNatTrans`, `Stacks.DerivedHom.ExtensionOfScalars.derivedHomBaseChange_homEquiv`, `Stacks.DerivedHom.ExtensionOfScalars.derivedHomBaseChange_naturality`, `Stacks.DerivedHom.ExtensionOfScalars.derivedHomBaseChange_naturality_assoc`, `Stacks.DerivedHom.ExtensionOfScalars.internalHomBaseChange`, `Stacks.DerivedHom.ExtensionOfScalars.internalHomBaseChange_whiskerLeft`, `Stacks.DerivedHom.ExtensionOfScalars.tensorLeftComparison`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
