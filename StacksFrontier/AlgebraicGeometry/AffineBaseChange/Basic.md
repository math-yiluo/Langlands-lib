# Local detection of isomorphisms and quasi-coherent pullback

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

In the namespace `Stacks.AlgebraicGeometry.AffineBaseChange`, `isIso_of_isIso_stalk` tests a map of modules on a scheme on its abelian-group stalks. It uses the stalkwise criterion for sheaves of abelian groups and reflection of isomorphisms by the underlying presheaf functor. By the stalk comparison for restriction, `isIso_of_isIso_restrict` consequently tests invertibility on any open cover. For a morphism between quasi-coherent modules on Spec R, `isIso_of_isIso_moduleSpecΓ` tests invertibility on global sections, transporting along the natural isomorphisms from the tilde of global sections.

The inverse image of a quasi-coherent module is quasi-coherent for an open immersion (`isQuasicoherent_pullback_of_isOpenImmersion`), for a map between affine schemes (`isQuasicoherent_pullback_of_isAffine`), and for any map of schemes (`isQuasicoherent_pullback`, Stacks Tag 01BG). For open immersions, pullback is isomorphic to restriction. The affine case uses the inverse-image result for maps of spectra, transported across the affine identifications. For an arbitrary f, cover the source by affine opens U lying over affine opens V of the target. The restriction of the pullback to U is isomorphic to the affine pullback of the restriction to V; these restrictions have presentations and give quasi-coherence on the source.

The global-sections criterion assumes quasi-coherence on both sides; the two local criteria do not.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChange/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
