# Testing finite type and coherence by affine pushforward

Module `StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosedImmersionCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism `f : Z ⟶ X` and a quasi-coherent module `G` on `Z`, `isFiniteType_of_isFiniteType_pushforward_unconditional` shows that if `f_*G` is of finite type, so is `G`. This direction uses no Noetherian hypothesis. `specModulePushforwardIso` identifies the modules over affine opens: sections of the direct image on an affine open of `X` are sections of `G` on the affine preimage with restricted scalars. A finite set of generators over the smaller scalar ring also generates over the larger ring. The supporting isomorphisms relate restriction along scheme isomorphisms, affine spectra and pushforward; `moduleSpecΓ_pushforward_specMap` is the section-level computation for a map of spectra.

For a closed immersion of locally Noetherian schemes, `isFiniteType_pushforward` gives the converse for quasi-coherent modules: the preimage section ring is a quotient on each affine open, so generators over it already generate over the original ring. Using the coherence criterion for quasi-coherent finite-type modules, `isCoherent_pushforward_iff` states that `f_*G` is coherent exactly when `G` is. Its descent direction, `isCoherent_of_isCoherent_pushforward`, only needs an affine morphism and local Noetherianity of the source. The converse is not claimed for general affine morphisms.

The module docstring also announces a finite-type equivalence along a closed immersion and the coherence assertion of Tag 0BK2 for closures of points; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentPushforwardCriteria/ClosedImmersionCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 15 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ClosedImmersionCoherence.isCoherent_pushforward_pointClosure_iff`, `Stacks.AlgebraicGeometry.ClosedImmersionCoherence.isFiniteType_of_isFiniteType_pushforward`, `Stacks.AlgebraicGeometry.ClosedImmersionCoherence.isFiniteType_pushforward_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
