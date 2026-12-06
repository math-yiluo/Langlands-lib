# Small localization and detecting power torsion

Module `StacksFrontier.RingTheory.Dualizing.TorsionComplete.SmallLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A : Type u` be a commutative ring and `S` a submonoid with `Small.{v} S`. Then `LocalizedModule S M` is `v`-small for `M : ModuleCat.{v} A` (`Dualizing.small_localizedModule`), so localization can be taken inside `ModuleCat.{v} A` although `A` may live in another universe.

## Main definitions and results

- `Dualizing.smallLocalization S M`, the localization `S⁻¹M` shrunk into universe `v`, with its map `Dualizing.smallLocalizationMk S M`, which is a localization map (instance `Dualizing.isLocalizedModule_smallLocalizationMk`).
- `Dualizing.smallLocalizationFunctor S`, the resulting additive endofunctor of `ModuleCat.{v} A`; it is exact and preserves finite limits and colimits. `Dualizing.smallLocalizationUnit S : 𝟭 ⟶ smallLocalizationFunctor S` is the unit.
- `Dualizing.isIso_smallLocalizationUnit_app_obj`, `Dualizing.smallLocalizationFunctor_map_smallLocalizationUnit_app` and `Dualizing.isIso_smallLocalizationFunctor_map_smallLocalizationUnit_app`: the unit is invertible at `S⁻¹M`, and the functor carries the unit at `M` to the unit at `S⁻¹M`.
- `Dualizing.isZero_smallLocalization_iff`: `S⁻¹M = 0` iff each element of `M` is killed by some element of `S`.
- `Dualizing.isIPowerTorsion_iff_isZero_smallLocalization`: for a finite set `s ⊆ A`, `M` is `span s`-power torsion iff `M_f = 0` for every `f ∈ s` (localization at `Submonoid.powers f`, which is small). The converse direction puts `span s` in the radical of the annihilator of each element and uses finite generation.
- `Dualizing.derivedPowerTorsionProperty_iff_isZero_mapDerivedCategory`: if `span s = I`, an object `X` of `D(A)` has `I`-power-torsion cohomology iff the derived functor of each localization `M ↦ M_f`, `f ∈ s`, kills `X`; derived localization commutes with cohomology since the functor is exact.

The module docstring also lists a result on the action of the inverted element on a derived localization; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TorsionComplete/SmallLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.isIso_smul_mapDerivedCategory_smallLocalization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
