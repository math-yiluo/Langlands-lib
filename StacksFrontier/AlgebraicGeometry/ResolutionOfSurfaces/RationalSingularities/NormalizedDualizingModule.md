# Global sections and the trace pairing for dualizing modules

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedDualizingModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a rational singularity situation f : X → Spec A, the structure map induces a ring isomorphism A ≃ Γ(X, 𝒪_X) (`structureRingEquiv`, [Stacks, Tag 0B4Y]); `globalFunctionsModule` is the resulting A-module structure on Γ(X, 𝒪_X). Evaluation at 1 therefore identifies A-linear maps from the global functions to an A-module N with elements of N (`unitGlobalSectionsHomEquiv`). For a sheaf of modules F, maps 𝒪_X → F likewise correspond bijectively to global sections of F (`unitSectionHom`, `bijective_unitSectionHom`).

`globalSectionsMap` is global sections of a morphism of 𝒪_X-modules as an A-linear map. Given an A-linear trace t on global sections of ω_X with values in ω_A, `tracePairing` sends a sheaf morphism φ : F → ω_X to t ∘ H⁰(φ). The file defines this pairing; it does not assert that a trace exists with bijective pairing. The module docstring announces the normalization condition on ω_X, the trace isomorphism and the uniqueness of a normalized dualizing module; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedDualizingModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 9 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
