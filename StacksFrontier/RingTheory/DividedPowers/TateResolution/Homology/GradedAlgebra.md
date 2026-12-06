# The differential graded algebra axioms

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.Homology.GradedAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The class `IsDifferentialGradedAlgebra 𝒜 d`, for an `R`-linear map `d : A →ₗ[R] A` on an `R`-algebra `A` with an ℕ-grading `𝒜`, requires `d` to vanish on `𝒜 0` (`d_grade_zero`), to map `𝒜 (n + 1)` into `𝒜 n` (`d_mem`), to square to zero (`d_sq_zero`), and to satisfy `d (x * y) = d x * y + (-1) ^ i • (x * d y)` for `x ∈ 𝒜 i` and homogeneous `y` (`leibniz`).

The module docstring also describes cycles, boundaries and the homology quotient with its ring, algebra and grading; none of these is in the file, which holds only the predicate.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/Homology/GradedAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 6 are kept. The 35 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
