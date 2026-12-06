# Whole-domain identifications for relative Proj chart maps

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.TwistIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a sheaf of graded algebras on a scheme `S` (`SheafGradedAlgebra S`). For affine opens `U ⊆ V` of `S`, the graded restriction map `Γ(V, A) → Γ(U, A)` induces a map of projective spectra whose open domain is all of `Proj Γ(U, A)`. `projInclusionTopSection` uses this equality of opens to map `Proj Γ(U, A)` into the open domain scheme, and `projInclusionTopSection_ι` shows that its composite with the inclusion of the domain is the identity.

`projInclusionMap_eq_comp` identifies the everywhere-defined morphism `projInclusionMap A U V h hU hV : Proj Γ(U, A) ⟶ Proj Γ(V, A)` with this identification followed by the map on the domain; it holds by associativity of composition.

The module docstring announces that the comparison map on the `n`-th twisting sheaves along this morphism is an isomorphism; that result is not in the file, which holds only the factorization of the morphism of schemes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/TwistIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProj.isIso_projInclusionTwistComposite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
