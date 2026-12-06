# Localization of derived Hom and Ext

Module `StacksFrontier.RingTheory.Dualizing.LocalizedExt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative Noetherian ring, `T` a multiplicative submonoid, `M` a finite `A`-module, and `K ∈ D(A)` bounded below. `isIso_derivedHomBaseChange_localization` applies flat base change to the pseudo-coherent source `M[0]`; `localizedDerivedHomIso` gives the corresponding isomorphism from scalar extension of `RHom_A(M[0], K)` to `RHom_{T⁻¹A}((T⁻¹M)[0], K_T)`. For a chosen model of derived extension it requires a comparison exhibiting the left-derived functor. `localizedSingleIso` identifies the extension of a module in degree zero with its localization in degree zero.

`localizedDerivedHomHomologyIso` passes to `H^i` using exactness of localization, with the target viewed by restriction of scalars. `localizedExtLinearEquivOfDerivedHom` composes with the Ext–cohomology equivalences on both sides to identify `T⁻¹Ext^i_A(M[0], K)` and `Ext^i_{T⁻¹A}((T⁻¹M)[0], K_T)` linearly over `T⁻¹A` for every integer `i`. Boundedness below suffices here; it does not assert finiteness of these modules for arbitrary `K`. See [Stacks 0E1V](https://stacks.math.columbia.edu/tag/0E1V).

The module docstring also announces the nonvanishing equivalence for the two `Ext` modules and the naturality of these comparisons in the module; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalizedExt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 8 are kept. The 8 left out are not needed by the results for which the extract is made: `Dualizing.dualizingDerivedHomFunctor_map_eq`, `Dualizing.localizedDerivedHomHomologyIso_naturality`, `Dualizing.localizedDerivedHomIso_naturality`, `Dualizing.localizedExtLinearEquivOfDerivedHom_apply_mk`, `Dualizing.localizedExtLinearEquivOfDerivedHom_naturality`, `Dualizing.localizedSingleIso_inv_naturality`, `Dualizing.localizedSingleIso_naturality`, `Dualizing.localized_ext_nontrivial_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
