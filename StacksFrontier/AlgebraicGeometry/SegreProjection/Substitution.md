# Graded substitutions for the Segre ring

Module `StacksFrontier.AlgebraicGeometry.SegreProjection.Substitution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R`, with variable types `X` and `Y` in one universe, `substLeft R X Y j` is the `R`-algebra map from `MvPolynomial X R` to the Segre ring `segre R X Y` sending `x_i` to `x_i y_j` for fixed `j`, and `substRight R X Y i` sends `y_j` to `x_i y_j` for fixed `i`. For `p` homogeneous of degree `d`, `val_substLeft` and `val_substRight` express the substituted polynomial in `MvPolynomial (X ⊕ Y) R` as the fixed variable to the power `d` times the inclusion (`inclLeft`, `inclRight`) of `p` into the corresponding group of variables; this is Euler's identity. The identities `substLeft_mul_comm` and `substRight_mul_comm` exchange the two substitutions applied to `p` and `q` homogeneous of the same degree, by commuting those fixed-variable powers.

The maps `substLeftGraded` and `substRightGraded` are the same maps as graded ring homomorphisms from the total-degree grading to `grading R X Y`; gradedness (`substLeft_mem_grading`, `substRight_mem_grading`) comes from factoring through the presentation by polynomials on pairs and the variable renamings into it. Their generator formulas are `substLeftGraded_X` and `substRightGraded_X`.

The module docstring also announces that the domains of definition of these substitutions cover `Proj` of the Segre product; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreProjection/Substitution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 22 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SegreProjection.basicOpen_genSub_le_mapDomain`, `Stacks.AlgebraicGeometry.SegreProjection.iSup_mapDomain_substLeftGraded_eq_top`, `Stacks.AlgebraicGeometry.SegreProjection.iSup_mapDomain_substRightGraded_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
