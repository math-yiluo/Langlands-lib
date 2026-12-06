# Restriction and local presentations of symmetric pieces

Module `StacksFrontier.AlgebraicGeometry.SymmetricSituation.SliceRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous and cocontinuous functor of sites and a locally bijective map from the ring presheaf to a ring sheaf, `sheafificationRestrictionIso` identifies sheafification after restriction with restriction after sheafification, assuming weak abelian-group sheafification and local-bijectivity compatibility on both sites. The comparison is induced from the restricted sheafification unit. Sectionwise symmetric powers commute with precomposition by definition (`pushforward₀_symmetricAlgebraPiece`), so `symmetricPieceOverIso` gives the corresponding comparison on a slice site.

For a covering family `X_i`, `isQuasicoherent_piece_of_presentations` proves that the degree-n piece is quasi-coherent if the symmetric piece of the restricted module has a presentation on each slice over `X_i`. The proof transports the presentations through the slice isomorphisms. Their existence is a premise here. The module docstring also announces the same commutation for the tensor powers, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricSituation/SliceRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 10 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SliceAlgebra.pushforward_obj_eq_pushforward₀_obj`, `Stacks.SliceAlgebra.pushforward₀_tensorAlgebraPiece`, `Stacks.SliceAlgebra.restrictScalars_id_obj`, `Stacks.SliceAlgebra.tensorPieceOverIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
