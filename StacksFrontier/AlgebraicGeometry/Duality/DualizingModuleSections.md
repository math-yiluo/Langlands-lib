# Affine sections of a dualizing module

Module `StacksFrontier.AlgebraicGeometry.Duality.DualizingModuleSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be locally Noetherian, ω quasi-coherent, and suppose ω placed in degree n is dualizing. For every affine open U, `Stacks.Duality.isDualizingComplex_single_specModule` proves that the degree-zero complex on Γ(U,ω), written `specModule ω hU`, is dualizing over A = Γ(U,𝒪_X), the derived category of A being read at `HasDerivedCategory.standard` and D(𝒪_X) at any model `HasDerivedCategory.{w}`. The affine ring-theoretic dualizing model D for ω in degree n has no other cohomology: restriction and associated sheaf are exact, and the latter reflects zero objects. Taking global sections of the comparison in degree n identifies Hⁿ(D) with Γ(U,ω). The single-degree identification and invariance under shifts then give the result in degree zero.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
