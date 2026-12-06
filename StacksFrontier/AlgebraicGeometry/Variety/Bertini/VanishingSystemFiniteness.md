# Finiteness of global sections for Bertini linear systems

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X → Spec k` over a field and a module F on X, `globalSections_eq_globalSectionsOverField` identifies the two k-module constructions on global sections because their scalar maps agree. `finrank_globalSections_eq` transports dimensions across the resulting linear equivalence. For proper f and coherent F, `finiteDimensional_globalSections` transfers degree-zero coherent finiteness to the Bertini section space.

For X proper over k and L invertible, `finiteDimensional_globalSections_tensorPowModule` applies to every integer tensor power of L, which is coherent on the locally Noetherian X. For a closed subscheme Z defined by ideal-sheaf data, `moduleFinite_subschemeSections` proves that `Γ(Z, L^(⊗n)|_Z)` is finite over k. The closed immersion gives properness of Z over k, and the restricted power is coherent because Z is locally Noetherian. No numerical bound on its dimension is asserted.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/VanishingSystemFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
