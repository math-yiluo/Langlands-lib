# Pointwise evaluation respects equality of twist sections

Module `StacksFrontier.AlgebraicGeometry.TwistRigidity.Pointwise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`twist_val_congr`: two equal sections of a twist 𝒪(n) on an open of Proj have equal values at each point of the open; the proof is a rewrite along the equality. The module docstring also announces pointwise arithmetic in the local rings, the pointwise formula for the product of two twist sections and the restricted homogeneous sections; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistRigidity/Pointwise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistRigidity.absoluteTwistProduct_apply`, `Stacks.AlgebraicGeometry.TwistRigidity.degreeSectionOn`, `Stacks.AlgebraicGeometry.TwistRigidity.degreeSectionOn_apply`, `Stacks.AlgebraicGeometry.TwistRigidity.degreeSectionOn_mul_apply`, `Stacks.AlgebraicGeometry.TwistRigidity.eq_of_mkOne_mul_eq`, `Stacks.AlgebraicGeometry.TwistRigidity.isUnit_mkOne`, `Stacks.AlgebraicGeometry.TwistRigidity.mkOne_mul_mk`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
