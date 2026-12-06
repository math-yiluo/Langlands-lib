# Underlying module of a graded algebra sheaf

Module `StacksFrontier.AlgebraicGeometry.Constructions.GradedAlgebraSheafQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded algebra sheaf with commutative homogeneous multiplication on a scheme, `gradedDirectSumHom` compares the direct sum presheaf of its pieces to the module underlying the ungraded algebra sheaf. The structure map compatibility (`structureHom_comp_toTotalSheaf`, by `rfl`) and the local injectivity and surjectivity of the sheafification unit of the ungraded realization (`isLocallyInjective_toTotalSheaf`, `isLocallySurjective_toTotalSheaf`, read off the sheafification itself) give `gradedDirectSumIsoUnderlyingModule`: that module is the sheafification of the direct sum presheaf.

If the negative graded pieces are zero, `gradedCoprodIsoUnderlyingModule` identifies the module with the coproduct of the pieces indexed by natural numbers. The inclusion of the nonnegative sum into the integer-indexed sum, composed into `gradedCoprodDirectSumHom`, gives the same sheafification, and sheafification carries the presheaf sum to the sheaf coproduct.

`isQuasicoherent_gradedAlgebraSheaf` consequently proves that the resulting algebra sheaf is quasi-coherent when the negative pieces vanish and the coproduct of its nonnegative pieces is quasi-coherent. Quasi-coherence of this coproduct is an explicit hypothesis. The quasi-coherence of the symmetric algebra of a quasi-coherent module (Tag 01CK), which the module docstring presents as the consequence of the file, and its `ℤ`-indexed variants are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/GradedAlgebraSheafQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_symmetricAlgebraSheaf`, `Stacks.RelativeSpec.isQuasicoherent_intCoprod`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
