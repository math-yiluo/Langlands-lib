# Global sections and pushforward preserve colimits on affine schemes

Module `StacksFrontier.AlgebraicGeometry.PushforwardColimits.Gamma`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`preservesColimit_moduleSpecΓFunctor` proves that the global-sections functor on `Spec R` preserves the colimit of a diagram of quasi-coherent modules, the colimit being taken in `R`-modules. The diagram is isomorphic to the `tilde` of a diagram of `R`-modules; `tilde` preserves colimits, and its composite with global sections is isomorphic to the identity.

For a ring map `φ : R ⟶ T`, `preservesColimit_pushforward_specMap` proves the same for the direct image along `Spec.map φ`. Global sections of the direct image are global sections with scalars restricted along `φ`, which preserves colimits, so the colimit comparison becomes invertible on global sections; both of its sides are quasi-coherent, so it is invertible. The step on global sections is the general cancellation lemma `isIso_map_colimit_post`: if `G` preserves the colimit of `D ⋙ F` and `F ⋙ G` preserves that of `D`, then `G` carries the comparison `colimit (D ⋙ F) ⟶ F.obj (colimit D)` to an isomorphism. The results assume that colimits of the diagram's shape exist in the module categories involved.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardColimits/Gamma.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
