# Coherent higher direct images for modules with proper support

Module `StacksFrontier.AlgebraicGeometry.ProperSupportCoherent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine `i : Z ⟶ X`, a quasi-coherent `G` on `Z`, and any `f : X ⟶ S`, `rightDerivedPushforwardCompIso` identifies `Rⁿ(i ≫ f)_* G` with `Rⁿ f_*(i_* G)` (`rightDerivedPlusPushforwardCompIso` in the `ℤ`-indexing). The Leray comparison collapses since `G` is `i_*`-acyclic and the `i_*`-images of injectives are `f_*`-acyclic. `nonempty_rightDerivedPlusPushforwardCompIso` extends existence of the comparison to all integer degrees, with both sides zero in negative degree.

Suppose `S` locally Noetherian, `f` locally of finite type, and `F` quasi-coherent of finite type with support proper over `S`. `exists_isProper_rightDerivedPlus_iso` descends `F` to a coherent `G` on its scheme-theoretic support, a closed subscheme proper over `S`. Applying the affine comparison to its immersion gives the same higher direct images. `isCoherent_rightDerivedPlus_of_isProperOver_supp` concludes that every `Rᵖ f_* F` is coherent, given the hypothesis `h02O5` that higher direct images of coherent modules along proper morphisms to `S` are coherent. It is the support, not `f` itself, that is required proper.

The module docstring also lists the coherence of `f_* F` and the case of an affine `f`, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_pushforward_of_isProperOver_supp`, `Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_rightDerivedPlus_of_isAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
