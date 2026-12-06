# Smoothness of a zero scheme from an open piece and a jet condition

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniJacobianDivisorOpenGlue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be over a perfect field k, with all local rings regular, and let `Z(t)` be the zero scheme of a global section t of an invertible module L. Assume `Z(t)` is locally of finite type over k. Let `u : W → X` be an open immersion such that the inverse-image zero scheme in W is smooth over k via the composite with u and the structure map of X. If `t_y ∉ 𝔪_y²L_y` for each y in the support of `Z(t)` outside the image of u, then `Z(t)` is smooth over k (`AlgebraicGeometry.smooth_zeroScheme_of_smooth_comap_of_forall_notMem_maximalSqSmul`).

Smoothness is checked at each point of `Z(t)`. At a point over the image of u, the open piece `W ×_X Z(t)` is identified with the subscheme of the inverse image by the cartesian square, and locality of smoothness on the source applies. At the remaining points the pointwise Jacobian criterion over the perfect field applies.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniJacobianDivisorOpenGlue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
