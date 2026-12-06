# Coherence of zero sheaves and transport by isomorphism

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.Coherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, in an arbitrary universe u; coherence is `SheafOfModules.IsCoherent` (Tag 01BV).

- `isZero_over_of_isZero`: restriction to an open U sends a zero sheaf of modules to a zero sheaf. A zero sheaf is the free sheaf on the empty type, and restriction is a left adjoint, so it preserves free sheaves.
- `isCoherent_of_iso`: if M ≅ N and N is coherent, then M is coherent. Finite type transports along the isomorphism; for the kernel condition on an open U, composing a map from a finite free sheaf with the restricted isomorphism leaves its kernel unchanged up to isomorphism.
- `isCoherent_of_isZero`: a zero sheaf of modules is coherent. It is of finite type, and on any open every map from a finite free sheaf to it is zero, so its kernel is the finite free sheaf itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/Coherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
