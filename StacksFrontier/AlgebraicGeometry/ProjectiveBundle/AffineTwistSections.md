# Degree one of the symmetric algebra

Module `StacksFrontier.AlgebraicGeometry.ProjectiveBundle.AffineTwistSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring and M an A-module. `SymmetricAlgebra.grading` is the grading of `Sym_A(M)` by symmetric powers. The canonical linear map `M → Sym_A(M)` factors into its degree-one summand as `SymmetricAlgebra.toGradingOne`; `coe_toGradingOne` recovers the original generator after inclusion in the full algebra. The image of the original linear map is precisely that summand by `mem_grading_one_iff`: the first power of the image submodule is the image submodule itself.

The module docstring also announces the canonical map from M to the global sections of 𝒪(1) on Proj of the symmetric algebra, a vanishing criterion and non-injectivity for it, and a covering of that Proj by standard opens of degree-one elements; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.7.1 | `grading` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveBundle/AffineTwistSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `SymmetricAlgebra.adjoin_grading_one_eq_top`, `SymmetricAlgebra.iSup_basicOpen_eq_top_of_span`, `SymmetricAlgebra.iSup_basicOpen_toGradingOne_eq_top`, `SymmetricAlgebra.not_injective_toTwistSections`, `SymmetricAlgebra.toTwistSections`, `SymmetricAlgebra.toTwistSections_eq_zero_of_forall_mul_eq_zero`, `SymmetricAlgebra.toTwistSections_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
