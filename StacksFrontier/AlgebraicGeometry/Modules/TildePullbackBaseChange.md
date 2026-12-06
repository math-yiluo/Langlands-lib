# Recognizing scalar extension from the pulled-back associated sheaf

Module `StacksFrontier.AlgebraicGeometry.Modules.TildePullbackBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism of commutative rings f : R → S and a map g : M ⟶ N of R-modules, assume that the pullback of the associated sheaf map g̃ along Spec S → Spec R is an isomorphism. `bijective_baseChange_of_isIso_pullback_map_tilde` proves that the scalar extension S ⊗_R g (`g.hom.baseChange S`) is bijective. Naturality of the comparison `pullbackTildeIso` identifies the pulled-back map with the associated sheaf of this scalar extension, and the associated-sheaf functor, being fully faithful, reflects isomorphisms, so the scalar extension is an isomorphism of S-modules. `bijective_rTensor_of_isIso_pullback_map_tilde` gives the right-tensor version g ⊗_R S (`g.hom.rTensor S`) by the tensor symmetry. No hypothesis on S or f, such as flatness, is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/TildePullbackBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
