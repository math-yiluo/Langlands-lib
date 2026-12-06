# A matrix with the kernel of first-order evaluation

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniEvaluationMatrix`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`coeffMap_matrix` recovers a linear map from a finite coordinate space by taking the values on the standard basis as its coefficients. For a Bertini linear system, `finrank_eq_of_basis` and `basisIndexEquiv` identify the index set of any basis of size `m + 1` with the chosen parameter index `D.basisIndex`.

Suppose the base field `k` is algebraically closed, `X` is smooth over `k`, and the system satisfies `IsImmersive b' hb'` (its morphism to projective space, built from a generating basis `b'`, is an immersion). At a closed point `x` with `stacksTopologicalKrullDimAt X x = n`, `exists_evalMatrix_of_basis` gives, for any basis `b` indexed by `Fin (m + 1)`, a matrix `M` with `n + 1` columns, indexed by `D.basisIndex`, whose map `coeffMap M` is surjective and vanishes at a tuple exactly when the evaluation `evalCoord` of the sections `ψ(b i)` into `ℒ_x/𝔪_x²ℒ_x` vanishes at the tuple transported along `basisIndexEquiv b`. The basis `b` need not be `b'` and need not generate. The proof passes to the quotient of `k^{m+1}` by the kernel of the evaluation, which has dimension `n + 1` by the kernel-dimension count of hypothesis (3), chooses a basis of it, and reads the resulting surjection, transported along `basisIndexEquiv b`, as a matrix by `coeffMap_matrix`.

The module docstring also lists the fibre bound, the smooth-locus statement and the conclusion of Tag 0FD6 from the Jacobian criterion, and the same-basis case of the matrix; the file contains none of these.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniEvaluationMatrix.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.exists_evalMatrix`, `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_subset_smoothLocus_of_jacobian`, `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_subset_smoothLocus_of_jacobian_of_basis`, `Stacks.Bertini.FamilyDivisors.smooth_specializedDivisor_forGeneral_of_jacobian`, `Stacks.Bertini.FamilyDivisors.smooth_specializedDivisor_forGeneral_of_jacobian_of_basis`, `Stacks.Bertini.FamilyDivisors.topologicalKrullDim_fiber_nonSmoothToX_le_of_jacobian`, `Stacks.Bertini.FamilyDivisors.topologicalKrullDim_fiber_nonSmoothToX_le_of_jacobian_of_basis`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
