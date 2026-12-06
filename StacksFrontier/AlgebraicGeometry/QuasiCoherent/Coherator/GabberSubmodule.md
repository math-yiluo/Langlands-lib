# Cardinally generated quasi-coherent submodules containing sections

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.GabberSubmodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `F` on a scheme `X` and a compatible family `N U ⊆ Γ(F, U)` of submodules over the affine opens `U`, `gabberModule F N hN` is the subsheaf of sections lying locally in `N`, with inclusion `ιF` (a monomorphism, `mono_ιF`). `val` and `mk` pass between its sections and the sections of `F` lying locally in `N`; over an affine open its sections are the members of `N` (`val_mem`, `mkAffine`). `isLocalizedModule_gabber`: over a basic open `X.basicOpen a` of an affine open `U` its sections are the localization away from `a` of those over `U`, by the compatibility of `N`; hence it is quasi-coherent (`gabberModule_isQuasicoherent`).

`exists_presentation_of_span_eq_top` gives, for a module whose restriction to `Spec Γ(X, U)` is quasi-coherent, a presentation over `U` with generators indexed by any spanning set of `Γ(M, U)`. So if each `N U` is spanned by at most `κ` sections, `gabberModule F N hN` is `κ`-generated (`isCardinalGenerated_gabberModule`, via `isCardinalGenerated_of_exists_presentations`).

`exists_isCardinalGenerated_mem`: every section `s ∈ Γ(F, U)` lies in the image of a monomorphism `G ⟶ F` from a quasi-coherent `cardinalBound X`-generated module `G`. The section is closed up by `exists_bounded_compatible_family` to a compatible family of at most `cardinalBound X` sections over each affine open. This is the part of Gabber's theorem (Tag 077N) saying that such submodules jointly generate `F`; nothing about filteredness or colimits is proved.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/GabberSubmodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
