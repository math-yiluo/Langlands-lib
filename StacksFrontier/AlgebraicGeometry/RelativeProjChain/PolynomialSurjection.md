# Polynomial evaluation surjective in every homogeneous degree

Module `StacksFrontier.AlgebraicGeometry.RelativeProjChain.PolynomialSurjection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be an `ℕ`-graded commutative R-algebra with the image of R in degree zero and `x₀, …, x_n` in degree one. A polynomial homogeneous of degree d evaluates into `S_d` (`Stacks.AlgebraicGeometry.RelativeProjChain.aeval_mem_of_mem_homogeneousSubmodule`), as is seen on monomials. Thus evaluation defines the graded homomorphism `polyGradedHom`.

If the `x_i` generate S as an R-algebra, `surjective_gradedAddHom_polyGradedHom` gives surjectivity on each homogeneous piece. Take a preimage polynomial of a homogeneous element and project to the matching degree; the other degrees vanish after projection. `eventually_surjective_polyGradedHom` gives the same surjectivity in the eventual form. No injectivity of `R → S` and no Noetherian hypothesis is needed. The module docstring announces that `Proj S` is a closed subscheme of `ℙⁿ_R` through the induced morphism; that morphism and its closed-immersion property are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjChain/PolynomialSurjection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjChain.isClosedImmersion_projToProjectiveSpace`, `Stacks.AlgebraicGeometry.RelativeProjChain.isClosedImmersion_projToProjectiveSpaceGradeZero`, `Stacks.AlgebraicGeometry.RelativeProjChain.projToProjectiveSpace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
