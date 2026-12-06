# Finite type of a direct image between affine schemes

Module `StacksFrontier.AlgebraicGeometry.PushforwardCoherent.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module on `Spec A`, `finite_moduleSpecΓ` and `isFiniteType_of_finite_moduleSpecΓ` equate finite type with finiteness of the module of global sections. They use that such a module is isomorphic to the `tilde` of its global sections, and that a `tilde` is of finite type exactly when its module is finite.

For a finite ring map `φ : A → B`, `module_finite_restrictScalars` uses transitivity of module finiteness to view a finite `B`-module as finite over `A`. Global sections of pushforward along `Spec φ` are restriction of scalars, so `isFiniteType_pushforward_specMap` proves preservation of finite type for quasi-coherent modules. `isFiniteType_pushforward_of_isAffine` transfers this to a map of affine schemes with finite map on global rings, using `isFiniteType_pushforward_of_isIso` for the canonical isomorphisms with spectra. The isomorphism case does not require quasi-coherence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardCoherent/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
