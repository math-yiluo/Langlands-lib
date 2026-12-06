# Computing a pushforward stalk by base change to a local ring

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.PushforwardStalkBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X → Y` is quasi-compact and quasi-separated and `y ∈ Y`, `exists_linearEquiv_pushforwardStalk_appTop_pullback` identifies the global functions on `X ×_Y Spec 𝒪_{Y,y}` with the stalk `(f_* 𝒪_X)_y`, linearly over `𝒪_{Y,y}`. It sends the pullback of a section over `f⁻¹U`, for any neighbourhood `U` of `y`, to its stalk germ.

Choose an affine neighbourhood of `y`. Flat base change for functions over its quasi-compact quasi-separated inverse image gives the scalar extension to the local ring, and localization of sections computes the stalk; both sides are thus localizations of the same ring at the same submonoid, hence uniquely isomorphic. Naturality under restriction to a smaller neighbourhood gives the stated equality on all germs. The exported comparison is linear, not bundled as a ring isomorphism. The surjectivity statement in terms of sections over a neighbourhood, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/PushforwardStalkBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FormalFunctions.exists_appLE_eq_of_appTop_pullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
