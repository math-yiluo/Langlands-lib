# Internal Hom on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Modules.AffineInternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an R-module M of finite presentation, any R-module N and any internal-Hom package `H : SheafHom (Spec R).sheaf (tilde M) (tilde N)`, `internalHomTildeIso` gives an `InternalHomTildeIso R M N H`: an isomorphism `H.obj ≅ tilde (Hom_R(M, N))` together with the equation `inv_app_toOpen` making it canonical, namely that the inverse sends the global section associated to `f : M ⟶ N` to the section of `H` represented by `tilde.map f`. This is the internal-Hom assertion of Tag 01I8.

The private lemma `sheafHomObj_isQuasicoherent` shows that `H.obj` is quasi-coherent when `tilde M` is of finite presentation, by comparing `H` through `SheafHom.objIso` with the internal Hom for which `sheafHom_isQuasicoherent` (Tag 0AXZ) holds. The isomorphism is then the inverse of `Scheme.Modules.fromTildeΓ H.obj`, invertible by quasi-coherence, followed by `tilde` applied to the identification `sheafHomTildeΓLinearEquiv` of the global sections of `H` with `Hom_R(M, N)`; the equation follows from `tilde_adjunction_unit_map_counit`. The isomorphism projected out of the package, and its equation, which the module docstring names, are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01I8](https://stacks.math.columbia.edu/tag/01I8) | `InternalHomTildeIso` | internal_hom |
| [01I8](https://stacks.math.columbia.edu/tag/01I8) | `internalHomTildeIso` | internal_hom |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.1.1 | `sheafHomObj_isQuasicoherent` | special case |
| EGA | I 1.3.12 | `internalHomTildeIso` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/AffineInternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.comapFun_smul`, `AlgebraicGeometry.internalHomTildeIsoIso`, `AlgebraicGeometry.internalHomTildeIsoIso_inv_app_toOpen`, `AlgebraicGeometry.tildeOverTop`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
