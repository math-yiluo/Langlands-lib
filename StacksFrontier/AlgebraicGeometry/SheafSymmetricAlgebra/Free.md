# Symmetric powers of finite free module sheaves

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.Free`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite free module sheaf, the sectionwise degree-k symmetric power is already a sheaf (`isSheaf_symPow_free`). It is free on the multidegrees of total degree k, a finite indexing family (`freePieceFreeIso`). Sheafification therefore gives the same sections, identified by `freePieceEquiv` with the degree-k symmetric power of the finite free module of sections over each open. This comparison respects multiplication (`freePieceEquiv_mul`) and restriction (`resPiece_freePieceEquiv`).

A free module sheaf is quasi-coherent (`isQuasicoherent_freeModule`, for any index type), so every degree piece of its symmetric algebra is quasi-coherent by the general result for quasi-coherent sheaves (`isQuasicoherentPieces_free`). The resulting `freeSymGradedAlgebra` is the sheaf graded algebra used to describe charts of the projective bundle of a finite free sheaf.

The module docstring also lists compatibility of the comparison with the unit, which is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.1.1 | `isQuasicoherentPieces_free` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Free.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.freePieceEquiv_apply`, `Stacks.SymGraded.freePieceEquiv_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
