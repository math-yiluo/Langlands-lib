# Comparison of right adjoints across affine equivalences

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.AffineRightAdjoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`rightAdjointIsoOfSquare` compares right adjoints of two left adjoints identified through equivalences eR and eS on their source and target: from eS.functor ⋙ P ≅ Res ⋙ eR.functor and adjunctions P ⊣ a, Res ⊣ RH it gives eR.functor ⋙ a ≅ RH ⋙ eS.functor. It composes the commutative left-adjoint square with inverse equivalences and applies uniqueness of right adjoints.

For a ring map φ : R ⟶ S, `derivedTilde_comp_rightAdjointIso` applies this when D(R) and D(S) are identified by derived sheafification with the corresponding derived categories with quasi-coherent cohomology, at the locally small models. Given P ⊣ a on the sheaf side, a comparison of P with derived restriction of scalars, and a right adjoint RH to restriction of scalars, it gives (−)~ ∘ RH ≅ a ∘ (−)~ as functors out of D(R). That the sheafifications are equivalences, the left comparison, and both adjunctions are inputs.

The module docstring also announces a variant producing the adjunction for a functor conjugate to a left adjoint; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/AffineRightAdjoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Adjunction.ofSquare`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
