# Presentations and quasi-coherence of symmetric powers

Module `StacksFrontier.AlgebraicGeometry.SymmetricFree.Presentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with module universe at least those of objects and arrows, and with weak abelian-group sheafification compatible with local bijectivity, `Stacks.SymmetricFree.tensorSheafFreeIso` identifies the tensor product of two free module sheaves with the free sheaf on the product of their indexing sets. With abelian-group sheafification and a globally presented sheaf G, `SheafOfModules.symmetricPiecePresentationSucc` presents degree `k + 1` of its sheafified symmetric algebra by the monomials of degree `k + 1` in the generators, with relations indexed by pairs of an original relation and a monomial of degree k. The exact symmetric-power presentation complex supplies the cokernel, and freeness of symmetric powers of free sheaves identifies its terms with these free sheaves.

`SheafOfModules.symmetricPiecePresentation` includes degree zero using the structure-sheaf presentation. For quasi-coherent F on a scheme, `SliceAlgebra.isQuasicoherent_sheafifiedSymmetricPiece` applies these presentations on the slices of a quasi-coherent cover and obtains quasi-coherence in each natural degree. `RelativeProj.symmetricSituationOfQuasicoherent` supplies the relative Proj situation for this symmetric algebra.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CK](https://stacks.math.columbia.edu/tag/01CK) | `SliceAlgebra.isQuasicoherent_sheafifiedSymmetricPiece` | symmetric powers of a quasi-coherent module |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricFree/Presentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
