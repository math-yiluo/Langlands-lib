# Free rank is independent of the localization model

Module `StacksFrontier.RingTheory.LocalizedModule.FreeRankModelIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Module.nonempty_linearEquiv_pi_of_isLocalizedModule_of_isLocalization`: let `p` be a submonoid of a commutative ring `S`, `A₁`, `A₂` two localizations of `S` at `p`, and `f₁ : M → N₁`, `f₂ : M → N₂` two localizations of an `S`-module `M` at `p`, with `Nₖ` an `Aₖ`-module. If `N₁ ≃ₗ[A₁] (Fin r → A₁)`, then `N₂ ≃ₗ[A₂] (Fin r → A₂)`. The comparison isomorphisms `A₂ ≃ A₁` and `N₂ ≃ N₁` give an `S`-linear isomorphism `N₂ ≃ (Fin r → A₂)`, which is `A₂`-linear by `LinearEquiv.extendScalarsOfIsLocalization`.
- `Module.nonempty_linearEquiv_pi_localizedModule_away_of_bijective`: let `C` be a `B`-algebra whose structure map is bijective, `φ : X ≃ₗ[B] Y` with `Y` a `C`-module and `g ∈ B`. If `X_g` is free of rank `r` over `B_g`, then `Y_g` (localized at the image of `g`) is free of rank `r` over `C_g`. It follows from the first result, viewing `C_g` and `Y_g` as localizations over `B`.

The module docstring calls the second result `Module.nonempty_linearEquiv_pi_localizedModule_away_of_ringEquiv`; the file states it with a bijective structure map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalizedModule/FreeRankModelIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
