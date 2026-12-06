# Quasi-coherence of symmetric algebra pieces from local presentations

Module `StacksFrontier.AlgebraicGeometry.SymmetricSituation.Quasicoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a quasi-coherent module on a scheme X and `n ∈ ℤ`. `SliceAlgebra.isQuasicoherent_piece_of_symmetricPowerPresentations` proves quasi-coherence of degree n of the sheafified symmetric algebra, provided that on the slice site over every open of X the degree-n piece of the sheafified symmetric algebra of every globally presented module again admits a global presentation.

A quasi-coherent presentation of F supplies a cover with presentations on its slices. Applying the hypothesis there gives the local presentations of the degree-n piece, which imply quasi-coherence via the comparison with slice restriction. Preservation of presentations is assumed, not proved by this statement. The module docstring also announces the identification of the degree-one piece with F, and the resulting fact that quasi-coherence of the pieces forces F to be quasi-coherent; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricSituation/Quasicoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `PresheafOfModules.symmetricAlgebraGenIso`, `PresheafOfModules.symmetricAlgebraGenIso_hom`, `PresheafOfModules.symmetricAlgebraGen_injective`, `PresheafOfModules.symmetricAlgebraGen_surjective`, `SheafOfModules.isQuasicoherent_of_isQuasicoherent_sheafifiedSymmetricAlgebra_piece_one`, `SheafOfModules.sheafifiedSymmetricPieceOneIso`, `Stacks.RelativeProj.isQuasicoherent_of_forall_piece_isQuasicoherent`, `SymmetricAlgebra.ι_injective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
