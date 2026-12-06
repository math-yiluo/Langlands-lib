# Transporting units and counits across an adjoint square

Module `StacksFrontier.AlgebraicGeometry.QcohRestrictEquiv.MateUnitCounit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a square of four adjunctions and an isomorphism between the two composites of right adjoints, `beckChevalley` forms a mixed comparison `R₄ ⋙ L₂ ⟶ L₃ ⋙ R₁`, the mate of `e.inv`; by `beckChevalley_app` its component is a unit, the inverse of the square isomorphism, and a counit. The comparison `leftMate` between composites of left adjoints, the mate of `beckChevalley` along the other two adjunctions, is always invertible (`isIso_leftMate`): by `leftMate_eq` it is the conjugate of `e.inv` for the two composite adjunctions.

`map_unit_comp_beckChevalley` and `map_beckChevalley_comp_counit` compare the transported unit and counit across the square. Both are instances of Mathlib's unit and counit identities for mates. As a result, `isIso_map_unit_iff` and `isIso_map_counit_iff` transfer invertibility in both directions whenever the mixed comparison is an isomorphism at the relevant object. Invertibility of the left mate does not itself assert that of the mixed comparison. The module docstring also announces an identification of `leftMate` with `leftAdjointsCommOfRightAdjointsComm`, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohRestrictEquiv/MateUnitCounit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.CategoryTheory.leftMate_app_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
