# Kernels of quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.QcohLimits.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `φ : M ⟶ N` of quasi-coherent modules on a scheme `X`, `isQuasicoherent_kernel` proves the sheaf kernel quasi-coherent. On an affine open `U` and the principal open of `a ∈ 𝒪_X(U)`, the sections of `M` and `N` on the smaller open are localizations of their sections on `U`. Naturality identifies the restricted map with the localized linear map. Exactness of localization identifies the kernel of the localized map with the localization of the kernel, and sectionwise kernels identify those linear kernels with sections of the sheaf kernel. This verifies the principal-open localization criterion for quasi-coherence. No finite-generation or Noetherian assumption enters.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 4.1.1 | `isQuasicoherent_kernel` | kernel |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohLimits/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
