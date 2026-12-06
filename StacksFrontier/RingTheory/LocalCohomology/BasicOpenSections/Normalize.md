# Simultaneous denominator normalization for module sections

Module `StacksFrontier.RingTheory.LocalCohomology.BasicOpenSections.Normalize`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring, M an A-module and s a locally fractional section of M̃ on an open U ⊆ Spec A; names are in the namespace `Stacks.LocalCohomology`. `exists_pow_smul_smul_eq`: if s is m₁/g₁ on D(g₁) ⊆ U and m₂/g₂ on D(g₂) ⊆ U, then (g₁g₂)ⁿ • (g₂ • m₁) = (g₁g₂)ⁿ • (g₁ • m₂) for some n. At each prime of D(g₁g₂) the two fractions agree, so the difference is killed locally, and the local annihilation lemma gives a power of g₁g₂ killing it.

`exists_fintype_forall_eq_mk`: if U is quasi-compact, there are a finite index type, elements a_i ∈ M and b_i ∈ A with D(b_i) ⊆ U covering U, s = a_i/b_i on D(b_i), and b_j • a_i = b_i • a_j in M for all i, j. The proof takes a finite subcover by local fractions m_i/g_i, a bound N for the exponents of the pairwise identities, and b_i = g_i^(N+1), a_i = g_i^N • m_i. The module docstring cites Stacks Tags 01HR and 08D0.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/BasicOpenSections/Normalize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
