# Middle exactness of the graded character dual

Module `StacksFrontier.Algebra.DifferentialGraded.Module.CharacterDualExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring, let i : K → L and p : L → M be maps of left DG A-modules with im(i)=ker(p). In `DifferentialGraded.LeftModule`, `range_gradedMap_eq_ker` proves exactness in each degree. Its proof projects a preimage under i to the degree of the desired element; `gradedProjection_comm` ensures this projection commutes with any degree-preserving linear map.

`exists_dualPiece_preimage` says a degree-n character of L vanishing on i(K) is pulled back from a degree-n character of M. Restrict it to L⁻ⁿ, apply exactness of the ungraded ℚ/ℤ character dual to the degree −n sequence, then extend by zero in the other degrees.

`dualMap_exact` gives im(p^∨)=ker(i^∨) for the contravariant right DG modules. A kernel element splits into finitely many homogeneous characters, each still in the kernel, and the preceding lifting result applies to each. The theorem includes surjectivity of p in its hypotheses, although the middle exactness proof does not use it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/CharacterDualExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
