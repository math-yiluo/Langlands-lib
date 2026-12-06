# Finite transcendence degree of residue fields

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldTrdeg`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type commutative R-algebra T and a prime q of T, `Algebra.essFiniteType_residueField_of_finiteType` makes κ(q) essentially of finite type over R: localize at q, then pass to the residue quotient. For another prime p of R with a supplied κ(p)-algebra structure on κ(q) compatible with R, `Algebra.exists_trdeg_residueField_eq_natCast` shows that trdeg_{κ(p)} κ(q) is a natural number. Essential finite type descends from R along the scalar tower, giving a finite transcendence degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/ResidueFieldTrdeg.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
