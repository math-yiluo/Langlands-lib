# Finite-dimensional coherent cohomology over a field

Module `StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For k a field, f : X → Spec k proper and F a coherent `𝒪_X`-module, `finiteDimensional_cohomologyOverField_of_isProper` proves that Hⁿ(X, F) is finite-dimensional over k for every n, with the k-module structure of `cohomologyOverField k f F n` (induced by f). This is Stacks, Tag 02O6 over the base Spec k. `ProperCoherenceWitness.moduleFinite_cohomology` gives finiteness over Γ(Spec k, ⊤); `cohomologyOverField_eq_restrictScalars_appTop` and `moduleFinite_compHom_of_surjective`, applied to the isomorphism k ≅ Γ(Spec k, ⊤), carry it to k. `forall_finiteDimensional_cohomologyOverField_of_isProper` states the same for all coherent modules and all degrees at once, with coherence an explicit hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/OverFieldProper.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
