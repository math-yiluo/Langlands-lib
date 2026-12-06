# Very ample sheaves and an affine model of relative Proj

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a sheaf of graded algebras over S with ⊤ affine (`hS`). `topChart A hS`, the chart of the relative Proj of A over ⊤, is a morphism from the Proj of the graded ring of global sections; it is an isomorphism (`isIso_topChart`) and lies over S (`topChart_toBase`), where `projStructureHom A hS` is the structure morphism of that Proj to S.

`exists_immersion_proj_of_isRelativelyVeryAmple`: if L is invertible and relatively very ample for `f : X ⟶ S`, there are a quasi-coherent E and an immersion α from X into the Proj of the global sections of `symAlgebra E` with `α ≫ projStructureHom = f` and L ≅ α^* of the degree-one twisting sheaf. The proof composes the immersion of the hypothesis with the inverse of `topChart` and transports the twist through the chart identification.

`ProjCoordinateCut` is a `Prop`: for f locally of finite type and quasi-compact with ⊤ affine, every such immersion yields `HasImmersionTwistOver f L` (an immersion into a finite-dimensional projective space over S with L the pulled-back hyperplane sheaf). `hasImmersionTwistOver_of_isRelativelyVeryAmple` takes `ProjCoordinateCut` as a hypothesis and concludes `HasImmersionTwistOver f L` for f locally of finite type and quasi-compact, S affine and L invertible and relatively very ample. `ProjCoordinateCut` is proved in another file, as `Stacks.CoordinateImmersion.projCoordinateCut`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
