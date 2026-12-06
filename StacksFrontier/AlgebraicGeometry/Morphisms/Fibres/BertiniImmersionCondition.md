# Immersions and surjectivity of first-jet evaluation

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniImmersionCondition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a generating basis of a linear system `V → Γ(X, L)`, `IsImmersive` is the condition that `toProjectiveSpace` be an immersion. By `isImmersive_iff_isImmersion_toProjectiveSpaceOver` it is equivalent to the immersion condition for the morphism to `ℙⁿ_k` built from the same sections. Over an algebraically closed field, with X locally of finite type, `surjective_evalQuotient_of_isClosed` then gives surjectivity to `L_x/𝔪_x²L_x` at any closed point x.

The basis-free map `evalVector` sends a vector to the first jet of its section, and `range_evalCoord_sectionOf` shows that evaluation in any basis has the same range; so surjectivity of the evaluation does not depend on the basis (`surjective_evalCoord_sectionOf_iff`), and `surjective_evalCoord_sectionOf_of_isClosed` gives it in any basis from the immersion hypothesis at another. Under the same algebraic closedness and immersion hypotheses, if X is smooth over k and x is closed of local dimension n, the jet target has dimension `n + 1`. Hence `finrank_ker_evalCoord_of_smooth_of_basis` gives kernel dimension `dim V − (n + 1)`, and `succ_le_of_smooth_of_basis` gives `dim V ≥ n + 1`. The basis furnishing the immersion and the basis indexing the evaluated coefficients may differ. `exists_natCast_eq_topologicalKrullDimAt_of_isClosed` supplies such an n at every closed point of a smooth X.

The module docstring describes the independence of `IsImmersive` from the basis, its transport from one basis to another, and same-basis forms of the numerical results; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniImmersionCondition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 15 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
