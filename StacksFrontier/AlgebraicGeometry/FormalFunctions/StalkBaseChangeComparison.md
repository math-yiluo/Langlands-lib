# The canonical comparison for base change to a stalk

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.StalkBaseChangeComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact and quasi-separated morphism `f : X ⟶ Y` and `y ∈ Y`, `Stacks.FormalFunctions.bijective_stalkBaseChangeRestrictHom` proves that the canonical ring map (f_*𝒪_X)_y → Γ(X ×_Y Spec 𝒪_{Y,y}, 𝒪) is bijective.

The proof takes a linear equivalence from the right-hand side to the stalk, normalised on germs, and checks that its composite with the canonical map is the identity on germs. Every stalk element is a germ, so bijectivity of the equivalence gives bijectivity of this particular map. This is the degree-zero comparison for the structure sheaf and the specified stalk base change, not a comparison of higher direct images. The `IsIso` form announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/StalkBaseChangeComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FormalFunctions.isIso_stalkBaseChangeRestrictHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
