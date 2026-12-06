# Uniqueness of the left base-ring action on complexes

Module `StacksFrontier.RingTheory.Dualizing.BaseBimodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `baseAlgebra R` the differential graded algebra `R` in degree zero. For a cochain complex `M` of `R`-modules, `baseLeftAction M` is a left action of `baseAlgebra R` on `M`, obtained by transporting `baseHom` into the endomorphism algebra of `M` through `leftActionEquivHom`. `baseLeftAction_action_zero` computes it in degree zero as `a` times the identity cochain, and `baseLeftAction_action_of_ne` gives zero in every other degree, where the homogeneous piece of `baseAlgebra R` is zero. For a differential graded module `M` over a differential graded `R`-algebra `B`, `baseLeftAction_v_coe` evaluates the action on a homogeneous element as multiplication by the scalar, in every degree.

`baseLeftAction_unique` says that every left action of `baseAlgebra R` on `M` equals `baseLeftAction M`: each action map is `R`-linear and the unit acts as the identity, so a degree-zero element `a` acts as `a • 1`, and in nonzero degrees the only homogeneous element is zero.

The module docstring also announces the bimodule attached to a right module, its homomorphisms, the equality of bimodules with right modules and its consequence for the derived tensor product, and the bimodule attached to a complex; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/BaseBimodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 7 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
