# Composition and identity laws for module pullback and pushforward

Module `StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For morphisms f : X → Y and g : Y → Z of ringed spaces, with spaces, structure rings and module sheaves in one universe, the file records how the pushforward f_* = `modulePushforward f` and the pullback f^* = `modulePullback f` of sheaves of modules behave under composition, and the structure-sheaf map as a morphism of modules. The functors are defined in `StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace`.

## Main definitions and results

- `structureSheafHom_comp`: the structure-sheaf map 𝒪_Z → (f ≫ g)_*𝒪_X of a composite is that of g followed by the pushforward along g of that of f, by `rfl`.
- `modulePushforwardComp`: the isomorphism f_* ⋙ g_* ≅ (f ≫ g)_*, Mathlib's `SheafOfModules.pushforwardComp` at these data. Its components and those of its inverse are identities (`modulePushforwardComp_hom_app`, `modulePushforwardComp_inv_app`, simp lemmas proved by `rfl`).
- `modulePushforward_map_zero`: f_* sends a zero morphism to the zero morphism, by `rfl` (simp lemma).
- `modulePullbackId`: (𝟙 X)^* ≅ 𝟭, Mathlib's `SheafOfModules.pullbackId`.
- `structureSheafModuleHom f`: the map f^♯ : 𝒪_Y → f_*𝒪_X as a morphism of sheaves of 𝒪_Y-modules, the structure sheaves viewed as modules over themselves. `structureSheafModuleHom_comp` is its cocycle condition: the map for f ≫ g is the map for g followed by g_* of the map for f, by `rfl`.
- `modulePullbackUnitToUnit f`: the transpose f^*𝒪_Y → 𝒪_X; `homEquiv_modulePullbackUnitToUnit` says that the hom bijection of f^* ⊣ f_* sends it to `structureSheafModuleHom f`.

## Watch for

The pushforward laws hold definitionally, since taking preimages of opens is associative on the nose. The module docstring also announces a composition isomorphism for pullback with its characterization by mates, the identity law for pushforward, a comparison of pullbacks along equal morphisms and a lemma on preimages of opens; the file holds none of them.

The module docstring cites Tags 0096 and 0095.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/PullbackComp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 10 are kept. The 6 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.conjugateEquiv_modulePullbackComp_hom`, `RingedSpaceModuleAdjunction.modulePullbackComp`, `RingedSpaceModuleAdjunction.modulePullbackCongr`, `RingedSpaceModuleAdjunction.modulePushforwardId`, `RingedSpaceModuleAdjunction.modulePushforwardId_inv_app`, `RingedSpaceModuleAdjunction.opensMap_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
