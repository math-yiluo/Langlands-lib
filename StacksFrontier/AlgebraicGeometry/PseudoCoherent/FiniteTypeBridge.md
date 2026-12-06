# The affine finite-type criterion for pseudo-coherent morphisms

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.FiniteTypeBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If f : X → S is locally of finite type and U ⊆ f⁻¹(V) are compatible affine opens, `algebraFiniteType_appLE` makes A = Γ(X, U) a finite-type algebra over R = Γ(S, V) via the restricted pullback of sections. `algebraPseudoCoherent_appLE_iff` equates pseudo-coherence of the algebra A over R with relative pseudo-coherence of A as a module over itself relative to R, applying the finite-type algebra criterion.

`pseudoCoherent_iff_locallyOfFiniteType_and_relative` applies that criterion to every compatible affine pair: a pseudo-coherent morphism is precisely a locally finite-type morphism satisfying all those sections-level module conditions. This is a criterion in terms of ordinary rings of sections, not yet a statement about the relative derived structure sheaf.

The module docstring also announces that finiteness of type, or pseudo-coherence, of the section maps at every compatible affine pair gives `LocallyOfFiniteType`; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/FiniteTypeBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.locallyOfFiniteType_of_forall_appLE_finiteType`, `AlgebraicGeometry.locallyOfFiniteType_of_forall_appLE_pseudoCoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
