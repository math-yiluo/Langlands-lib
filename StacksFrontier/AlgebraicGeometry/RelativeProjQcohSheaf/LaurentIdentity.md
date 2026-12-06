# Invertibility of pulled-back module sheaves

Module `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `k : T′ → T` be a morphism of schemes and M an invertible module sheaf on the underlying ringed space of T, in the sense of `Stacks.SheafOfModules.IsInvertible`. `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.isInvertiblePullbackModule` gives invertibility of `pullbackModule k M` by applying preservation of invertible modules under ringed-space pullback to the underlying morphism of k. There is no condition on k. The module docstring announces the identity law for the comparison of integral tensor powers along `𝟙_T`; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentIdentity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.IdCompat`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.idCmp`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.idCompat_lhs`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.idCompat_of_succ`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.idCompat_rhs`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.idCompat_succ`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.idCompat_succ_iff`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.idCompat_zero`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.pieceIso_id`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
