# Derived coextension and restriction comparison data

Module `StacksFrontier.RingTheory.Dualizing.TrivialDualityRing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map `f : A →+* B` of commutative rings in one universe, modules in `max v u` and arbitrary models of the derived categories, the file sets up the functors and data used to compare derived coextension with derived Hom along `f`.

- `Dualizing.coextendScalarsToDerivedCategory f`: coextension of scalars on the homotopy category followed by localization to `D(B)`; it has a pointwise right derived functor with respect to quasi-isomorphisms (instance `Dualizing.coextendScalarsToDerivedCategory_hasPointwiseRightDerivedFunctor`, by K-injective resolutions).
- `Dualizing.homAlongToDerivedCategory f`: the same with values restricted to `A`-modules, in `D(A)`; `Dualizing.homAlongRestrictScalarsIso` identifies it with the previous functor followed by derived restriction of scalars.
- `Dualizing.coextendSingleUnit`: for a candidate derived functor `RF` with unit `α`, the induced map `Hom_A(B, M) → H^q(RF(M[-q]))`.
- `Dualizing.HomologyExtComparison f RF α`: a structure recording linear equivalences `H^q(RF K) ≃ Ext^q_A(B, K)` (restricted to `A`), natural in `K` and normalized on the image of `1 ∈ B` under `Dualizing.coextendSingleUnit`.
- `Dualizing.restrictScalars_mapDerivedCategory_isLeftAdjoint`: derived restriction of scalars is a left adjoint in any model, transported from the standard model (where `Dualizing.restrictScalarsDerived_adj_derivedHom` gives it) along uniqueness of localizations.
- `Dualizing.derivedHom_isRightDerivedFunctor` (instance): `Dualizing.derivedHom f` is a right derived functor of `coextendScalarsToDerivedCategory f` for its total derived unit.

The module docstring also announces the isomorphism `RHom(B, −)` restricted to `D(A)` `≅ RHom_A(B, −)` and the derived unit it is compared on; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TrivialDualityRing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 15 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.derivedCoextendScalarsCompDerivedRestrictScalarsIso`, `Dualizing.restrictedDerivedUnit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
