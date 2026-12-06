# Smoothness on an open neighborhood of a source point

Module `StacksFrontier.AlgebraicGeometry.SmoothAtFiber.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X → S` and `x ∈ X`, `InfinitesimalLifting.smoothAt_iff_exists_open_smooth_comp` identifies `SmoothAt f x` with existence of an open `U ∋ x` such that `U ↪ X →[f] S` is smooth. The comparison `smooth_ι_comp_iff_smooth_resLE`, that `U.ι ≫ f` is smooth if and only if the restriction `f.resLE ⊤ U le_top` used in the definition of `SmoothAt` is, uses the isomorphism between S and its top open and stability of smoothness under composition.

If an open immersion `j : P → X` has `f ∘ j` smooth, `smoothAt_of_smooth_comp` proves that f is smooth at every `j(z)` for `z ∈ P`. The open image of j supplies the neighborhood, and its inclusion followed by f is smooth via the isomorphism with P.

The module docstring also announces two further transfers, along composition with an open immersion and along isomorphisms of arrows, that the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SmoothAtFiber/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `InfinitesimalLifting.SmoothAt.comp_isOpenImmersion`, `InfinitesimalLifting.smoothAt_of_isomorphicArrow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
