# Sections of a free module on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Modules.FreeSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `Scheme.Modules.free` reads the free sheaf on an index type as a scheme module. For an affine scheme, `freeSpecRestrictIso` compares its restriction to the spectrum of the global section ring with the free sheaf there. Restriction along an open immersion carries free modules to free modules, which gives that isomorphism. Mathlib's `tildeFinsupp` identifies the sheaf associated with the free module `ι →₀ Γ(T, ⊤)` with the free sheaf, so `freeSpecModuleIso` identifies the module of sections of the restriction with `ι →₀ Γ(T, ⊤)`, and `freeSectionsEquiv` transports this to a `Γ(T, ⊤)`-linear equivalence between the global sections of the free module on `ι` and `ι →₀ Γ(T, ⊤)`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FreeSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
