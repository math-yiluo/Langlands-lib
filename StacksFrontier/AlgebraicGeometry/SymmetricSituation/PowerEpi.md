# Epimorphisms on symmetric powers

Module `StacksFrontier.AlgebraicGeometry.SymmetricSituation.PowerEpi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of module presheaves, `symmetricAlgebraPieceMap` acts on each integer-indexed symmetric piece by the induced sectionwise algebra maps and commutes with restrictions. If the map is locally surjective, `isLocallySurjective_symmetricAlgebraPieceMap` proves local surjectivity in every degree: lift all the factors of a homogeneous monomial on a common covering sieve, and use closure under addition and scalars. Negative degrees are zero.

For sheaves over a commutative ring sheaf, with abelian-group sheafification and the local-bijectivity condition, `symmetricDescHom` descends the sectionwise comparison to the sheafified symmetric algebras. An epimorphism of modules is locally surjective, so `epi_symmetricDescHom_app` gives an epimorphism on each sheafified piece. The comparison intertwines the generator maps (`symmetricDescHom_gen`) and therefore equals the map that the universal property of the symmetric algebra produces from `p` (`symmetricDescHom_eq_descComp`); so `epi_descComp_app_symmetric` says that this map, the second map of the sequence of Tag 01CJ, is an epimorphism in every degree. Exactness at the middle term of that sequence is not proved. The separate `symmetricPieceSheafifyIso` identifies the pieces obtained from a presheaf Q with those of a sheaf isomorphic to its sheafification, by the symmetric-algebra universal property. The module docstring also announces the transfer of a presentation and of quasi-coherence along this isomorphism, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricSituation/PowerEpi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 26 are kept. The 2 left out are not needed by the results for which the extract is made: `SheafOfModules.isQuasicoherent_sheafifiedSymmetricPiece_of_sheafifyIso`, `SheafOfModules.presentation_sheafifiedSymmetricPiece_of_sheafifyIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
