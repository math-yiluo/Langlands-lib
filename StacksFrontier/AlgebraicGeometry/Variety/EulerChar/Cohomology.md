# Sheaf cohomology with ground-field scalars

Module `StacksFrontier.AlgebraicGeometry.Variety.EulerChar.Cohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Sheaf cohomology on a scheme over a field carries the ground-field action by restriction of scalars from the ring of global functions.

`AlgebraicGeometry.cohomologyOverField` takes a field k, an explicit structure morphism f : X ⟶ Spec k, a sheaf of modules F and a degree n : ℕ. It evaluates the nth right-derived functor of global sections at F and restricts scalars along the map k → Γ(X, 𝒪_X) induced by f and the canonical identification of Γ(Spec k, 𝒪) with k. `AlgebraicGeometry.evaluationAdditive` supplies additivity of evaluation on the whole scheme.

The field, scheme and resulting k-module are in the same universe. Reference in the file is Tag 0BEF.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/EulerChar/Cohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
