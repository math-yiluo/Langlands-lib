# Top Čech cokernel and fully negative monomials

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TopDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In total degree `d`, `negativeTwistPart R n d` is the Laurent coefficient module supported on `negativeLaurentMonomials n d`, the exponents with all `n + 1` coordinates strictly negative. `topCechDiff` is the signed sum of inclusions of charts in which all but one variable can be inverted. By `range_topCechDiff` its image is the join of those charts, the module supported on monomials with at least one nonnegative exponent, since such a monomial belongs to the chart omitting that variable; the sign is invertible.

This support set and the fully negative support set partition the all-variable chart (`laurentMonomials_univ_eq_union`). `isCompl_negativeTwistPart` makes the associated submodules complementary inside that chart, and `topCechCohomologyEquiv` identifies the cokernel linearly with the fully negative module. `negativeLaurentMonomials_eq_empty_iff` shows that there is no fully negative monomial exactly when `-n ≤ d`, as a sum of `n + 1` strictly negative integers is at most `-n - 1`; hence `negativeTwistPart_eq_bot_of_le` gives vanishing for `d ≥ -n`. The computation here is of the Laurent Čech cokernel.

The module docstring also announces the kernel of the degree-zero differential, a basis of the cokernel indexed by the fully negative monomials, and the comparison with the two-chart computation for `n = 1`; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 20 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
