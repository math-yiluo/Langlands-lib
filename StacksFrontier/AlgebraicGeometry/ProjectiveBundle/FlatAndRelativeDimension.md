# Flatness of projective space over an arbitrary scheme

Module `StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FlatAndRelativeDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Proj.flat_toSpecZero_mvPolynomial` proves flatness of the structure map from the projective spectrum of a polynomial ring to the spectrum of its degree-zero part. The standard opens of the variables cover it, and their chart rings are flat over degree zero.

For the integral model in n+1 variables the degree-zero spectrum is terminal (`Proj.isTerminal_specGradeZero_mvPolynomialInt`), so the structure morphism of the integral model to the terminal scheme is flat (`flat_terminal_from_projectiveSpaceAtUniverse`). The structure morphism of projective n-space over a scheme S is the base change of this flat map (`flat_projectiveSpaceOver`). It is also locally of finite type by properness (`locallyOfFiniteType_projectiveSpaceOver`).

The module docstring also announces relative dimension n for projective n-space, flatness and relative dimension for the projective bundle of a free module sheaf, and local finite type for the projective bundle of a finite locally free one; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveBundle/FlatAndRelativeDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.fiberHomeoCompIso`, `AlgebraicGeometry.relativeDimension_of_iso_over`, `AlgebraicGeometry.relativeDimension_projectiveSpaceOver`, `Stacks.RelativeProj.locallyOfFiniteType_projectiveBundleToBase`, `Stacks.SymGraded.flat_freeProjectiveBundleToBase`, `Stacks.SymGraded.locallyOfFiniteType_freeProjectiveBundleToBase`, `Stacks.SymGraded.relativeDimension_freeProjectiveBundleToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
