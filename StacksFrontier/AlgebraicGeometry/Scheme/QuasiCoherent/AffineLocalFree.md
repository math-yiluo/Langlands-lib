# Restriction of free sheaves and affine associated sheaves

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineLocalFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restriction along an open immersion preserves free sheaves (`Stacks.Modules.freeRestrictIso`), because it carries the structure sheaf to the structure sheaf and preserves the coproduct giving the free sheaf. If F restricted along an open immersion g is finite locally free of rank r, `exists_restrict_iso_free_of_isOpenImmersion` transfers a local trivialization at a point y of the source to an open neighborhood of g(y) contained in the range of g, on which F is free of rank r; the comparison used is `restrictImageIso`, between restricting to an open W of the source and restricting to its image `g ''ᵁ W`.

Over an affine open U, `restrictFromSpecSectionsEquiv` identifies the global sections of the restriction of F along Spec Γ(X, U) ⟶ X with Γ(F, U), linearly over Γ(X, U). For quasi-coherent F the restriction is therefore the associated sheaf of that module (`tildeIsoRestrictFromSpec`).

The module docstring also announces a criterion for F to be finite locally free of rank r from its sections on an affine cover; that criterion is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineLocalFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Modules.isFiniteLocallyFreeOfRank_of_iso`, `Stacks.Modules.isFiniteLocallyFreeOfRank_of_module_affineOpens`, `Stacks.Modules.isFiniteLocallyFreeOfRank_restrict_fromSpec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
