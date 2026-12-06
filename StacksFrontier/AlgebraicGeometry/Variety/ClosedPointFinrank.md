# The residue-field map at a closed point over an algebraically closed field

Module `StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme X and `x ∈ X`, `AlgebraicGeometry.Scheme.fromSpecResidueField_toSpecΓ` identifies the composite `Spec κ(x) → X → Spec Γ(X, 𝒪_X)` with the spectrum of evaluation at x. The formula follows by factoring the point through the spectrum of its local ring and composing the resulting ring maps.

Let k be algebraically closed, `p : X → Spec k` locally of finite type, and x a closed point. `residueFieldIsoBase_inv_eq` identifies the inverse of `κ(x) ≃ k` with the composite `k → Γ(X, 𝒪_X) → κ(x)` given by p and evaluation. This is checked after applying the faithful spectrum functor, using naturality of `X → Spec Γ(X, 𝒪_X)` and the point formula. Thus `bijective_algebraMap_residueField_of_isClosed` shows bijectivity of the algebra map for precisely this k-algebra structure. The module docstring also announces that κ(x) has degree one over k and a statement on the cotangent space; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/ClosedPointFinrank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finrank_cotangentSpace_base_eq_of_isClosed`, `AlgebraicGeometry.finrank_residueField_of_isClosed`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
