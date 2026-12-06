# Coherence and restriction to an open cover

Module `StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations are in the namespace `Stacks.AlgebraicGeometry.PerfectCohomology`. `isFiniteType_of_iso` and `isQuasicoherent_of_iso` are aliases transporting finite type and quasi-coherence along an isomorphism of modules; `isCoherent_of_iso` does the same for coherence on a locally Noetherian scheme. `isFiniteType_pullback` preserves finite type under pullback along a morphism of schemes, as an instance of the corresponding result for sheaves of modules, and `isFiniteType_restrict` applies this to open immersions. `isCoherent_restrict` preserves coherence under restriction along an open immersion into a locally Noetherian scheme: restriction preserves quasi-coherence and finite type, and those properties give coherence over the locally Noetherian open.

For an affine open `V` of a scheme `X` and an `𝒪_X`-module `F`, `restrictIsoSpecTildeOfLocal` identifies `F|_V`, read on `Spec Γ(X, V)`, with the associated sheaf of its module of sections, assuming only that this restriction is quasi-coherent. With it, `isFiniteTildeOn_of_isCoherent_restrict` shows that coherence of `F|_V` gives condition (4) of Stacks Tag 01XZ at `V`: `F|_V` is the associated sheaf of a finite module, finiteness coming from finite type.

`isCoherent_of_cover_restrict` deduces coherence of `F` on a locally Noetherian scheme from coherence of its restriction to each member of an arbitrary open cover. The affine opens inside the members of the cover cover the scheme (`isOpenCover_affineOpens_subordinate`); the restriction of `F` to each of them is coherent, hence satisfies condition (4), and the criterion on an affine open cover (condition (5) of Stacks Tag 01XZ) gives coherence of `F`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
