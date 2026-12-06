# A diagram obtained by gluing compatible stages

Module `StacksFrontier.AlgebraicGeometry.LimitApproxFunctor.Stage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let α : Dw ⟶ Dx and β : Dw ⟶ Dy be natural transformations of diagrams of schemes with open-immersion components. `gluePairFunctor α β` glues Dx j and Dy j along Dw j at each stage, with the induced morphisms of gluings as transitions (`gluePairFunctor_obj`, `gluePairFunctor_map`). The two legs `gluePairFunctorInl` and `gluePairFunctorInr` are natural transformations from Dx and Dy with open-immersion components.

`preimage_opensRange_of_isPullback` says that in a cartesian square whose two vertical maps are open immersions, the upper open is the inverse image of the lower one. If the images of β are compatible by inverse image along the transitions, `isPullback_gluePairFunctorInl_app` makes the transition squares of the first leg cartesian; `isPullback_gluePairFunctorInr_app` does the same for the second leg, assuming it of α. Under both conditions, `isAffineHom_gluePairFunctor_map` gives affine transitions of the glued diagram when those of Dx and Dy are affine. `locallyOfFiniteType_terminal_from_gluePairFunctor_obj` and `quasiCompact_terminal_from_gluePairFunctor_obj` show that each glued stage is locally of finite type, resp. quasi-compact, over the terminal scheme when the stages of Dx and Dy are locally of finite type, resp. quasi-compact. The index category may lie in any universes. The statement that each glued stage is a compact space, announced in the module docstring, is not in this file. The file cites Stacks Project Tags 07RN and 01JA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxFunctor/Stage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.compactSpace_gluePairFunctor_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
