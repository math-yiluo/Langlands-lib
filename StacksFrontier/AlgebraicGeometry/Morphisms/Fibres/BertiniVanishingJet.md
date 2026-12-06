# Vanishing conditions and first jets

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniVanishingJet`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `ϕ : W → Q` and `T : W → M` be linear maps over a field. If `ϕ` is surjective, M is finite-dimensional, and `dim M + 1 ≤ finrank Q`, `exists_eq_zero_apply_ne_zero` gives v with `Tv = 0` and `ϕv ≠ 0`: lift `dim M + 1` independent vectors of Q and take a nonzero combination in the kernel of T.

For a locally finite type scheme over an algebraically closed field, a generating basis giving an immersion implies surjectivity of `evalVector` at every closed point (`surjective_evalVector_of_isImmersive`), by comparing its range with the coordinate evaluation. For a smooth scheme of local dimension n at the point, the first-jet space of the line bundle has dimension `n + 1`. Thus `exists_eq_zero_evalVector_ne_zero` gives a vector v satisfying the linear conditions `Tv = 0` but having nonzero first jet when `dim M ≤ n`. The construction `restrictSystem` restricts the section map to a submodule; `evalVector_ne_zero_restrictSystem_ker` asserts nonvanishing, not surjectivity, of first-jet evaluation on `ker T`. The case of two vanishing conditions and the general-position open of the subsystem, which the module docstring lists, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniVanishingJet.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 5 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.evalVector_ne_zero_restrictSystem_inf_ker`, `Stacks.Bertini.FamilyDivisors.exists_ne_zero_smooth_divisor_notMem_maximalSqSmul_restrictSystem`, `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_notMem_maximalSqSmul_restrictSystem`, `Stacks.Bertini.FamilyDivisors.restrictSystem_evalVector`, `Stacks.Bertini.FamilyDivisors.restrictSystem_sectionOf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
