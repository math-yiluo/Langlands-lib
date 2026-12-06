# Annihilation by a power of a homogeneous section

Module `StacksFrontier.AlgebraicGeometry.SectionRingChartBijective.Annihilator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible and `a, c_i` homogeneous sections of the same degree. Suppose finitely many affine opens `V_i ⊆ X_{c_i}` cover X. Then `exists_pow_mul_of_eq_zero_of_cover` says that if a homogeneous section u vanishes on `X_a`, then `ua^k = 0` in the section ring for some k. Trivializing by `c_i`, write `f_i = a/c_i`; then `X_a ∩ V_i = D(f_i)`. Affine localization supplies a power of `f_i` annihilating `u|_{V_i}`; taking a single exponent for the finite cover and using the sheaf condition (`eq_zero_of_resTop_eq_zero`) proves global vanishing. The opens `V_i` need not equal `X_{c_i}`.

For L ample and a of positive degree, `exists_pow_mul_of_eq_zero` obtains such a cover after passing to a genuine positive power of a in the common degree. The same nonvanishing open is preserved, and a power of this new section is still a power of the original a.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingChartBijective/Annihilator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
