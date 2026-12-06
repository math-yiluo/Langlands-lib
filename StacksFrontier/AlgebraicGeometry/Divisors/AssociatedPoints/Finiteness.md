# Finite modules of sections on affine opens

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isFiniteType_of_scheme_iso` transports finite type through a module isomorphism, keeping the local generating cover and transporting the finite generating families. For F quasi-coherent and of finite type on Spec R, `moduleFinite_of_isFiniteType_qc` proves that Γ(F, ⊤) is a finite R-module. The affine comparison identifies F with the sheaf associated to its global sections; finite type for an associated sheaf is finite generation of the underlying module.

`moduleFinite_sections_on_affine` transfers the result to an affine open U of a scheme X: the module Γ(F, U) is finite over Γ(X, U). The proof restricts F along Spec Γ(X, U) ⟶ X, which preserves finite type and quasi-coherence, and compares sections Γ(X, U)-linearly. There is no Noetherian hypothesis. The transport lemmas for depth and associated primes that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Finiteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `isAssociatedPrimeStacks_iff_mem_associatedPrimes`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
