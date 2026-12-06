# Quasi-coherence of the graded pieces of a symmetric algebra

Module `StacksFrontier.AlgebraicGeometry.SymAlgebraQcohPieces.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `E` on an arbitrary scheme `X`, `isQuasicoherentPieces_of_isQuasicoherent` proves `IsQuasicoherentPieces E`: every homogeneous piece, in each integer degree `n`, of the sheafified symmetric algebra `Scheme.Modules.symmetricAlgebra X E` is quasi-coherent.

On an affine open `V`, `pieceAt E V n` is the degree-`n` piece of the symmetric algebra of the `Γ(X, V)`-module `Γ(E, V)`. `toPieceₗ` compares its base change to `Γ(Spec Γ(X, V), W)` with the sections over `fromSpec ''ᵁ W` of the degree-`n` piece, by `a ⊗ x ↦ a · (x|_{f(W)})`; `appIso_inv_algebraMap` makes the two `Γ(X, V)`-actions agree. Naturality (`toPieceₗ_naturality`) follows from the semilinearity of the restriction maps and the naturality of `appIso` (`appIso_inv_restrict`), and gives the morphism of presheaves of modules `toPiece`.

On a basic open `D(g)` the comparison is bijective (`bijective_toPieceₗ_basicOpen`, for quasi-coherent `E`): both section rings are localizations of `Γ(X, V)` away from `g`, so the base-change theorem `isBaseChange_gradedRestrictₗ_int` carries over through `IsLocalizedModule`. Since the basic opens form a basis, `toPiece` is locally surjective and locally injective; sheafification then identifies the restricted graded piece with the associated sheaf `tilde (pieceAt E V n)` (`sheafificationIsoTilde`), so `isQuasicoherent_restrict_fromSpec_piece` holds. The global result follows by checking quasi-coherence on the affine opens of `X`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CK](https://stacks.math.columbia.edu/tag/01CK) | `isQuasicoherentPieces_of_isQuasicoherent` | symmetric powers of a quasi-coherent module, at the encoding Stacks.SymGraded.schemeSymAlgebra |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymAlgebraQcohPieces/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.AffinePieces.toPiece_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
