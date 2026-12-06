# Identifying a lower truncation by cohomology

Module `StacksFrontier.Algebra.Homology.DerivedCategory.TruncGEIsoOfCohomologyIsomorphisms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P and F be cochain complexes in an abelian category with a chosen derived category. Given α : P → F inducing isomorphisms on cohomology in degrees i ≥ a and Q(F) in D≥ᵃ, `exists_iso_Q_truncGE_of_isIso_homologyMap` gives an isomorphism Q(τ≥ᵃP) ≅ Q(F). The short exact sequence 0 → τ≤ᵃ⁻¹P → P → X₃ → 0 gives a distinguished triangle; Q(α) factors through Q(X₃) because there are no maps from Q(τ≤ᵃ⁻¹P), which is in D≤ᵃ⁻¹, to Q(F). The factor is an isomorphism on cohomology from degree a upward, and both objects have zero cohomology below a. Finally X₃ is quasi-isomorphic to τ≥ᵃP. The conclusion supplies an isomorphism rather than naming a chosen one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/TruncGEIsoOfCohomologyIsomorphisms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
