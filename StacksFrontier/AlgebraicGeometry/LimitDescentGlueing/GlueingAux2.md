# Two finite-presentation models agree after refinement

Module `StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.GlueingAux2`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be the vertex of a limit cone over a cofiltered diagram of quasi-compact quasi-separated schemes with affine transitions, indexed in the scheme universe. `exists_iso_of_isPullback_of_isPullback` takes two morphisms pA, pB of finite presentation (in the library's bundled sense) over one stage i and two cartesian squares presenting the same scheme Z over S as their base changes. It gives a transition m ⟶ i, the base changes pA', pB' of the models to stage m with their cartesian squares, cartesian squares presenting Z over S through them, and an isomorphism φ of the new models over stage m. Composing with φ carries one presentation of Z to the other, and composing with the projections recovers the original presentations.

The proof works in over-categories: the comparison of the two base changes to S descends to a morphism over a later stage, which becomes an isomorphism over a still later stage because it is one after base change to S. `isPullback_left_fst_of_overIso`, `left_fst_comp_of_overIso_eq` and `overPullback_inv_left_comp_fst` translate isomorphisms in over-categories into cartesian squares and equations on first projections.

The file cites Stacks Project Tags 01ZM and 081E.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/GlueingAux2.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
