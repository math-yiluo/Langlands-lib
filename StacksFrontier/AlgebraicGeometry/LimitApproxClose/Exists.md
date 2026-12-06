# Existence of charted subalgebras

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.Exists`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If f : W ⟶ Spec R is an open immersion, W is locally of finite type over the terminal scheme, and the standard open D(a) lies in the image of f, `finiteType_localization_away_of_basicOpen_le` proves that R[1/a] is of finite type over ℤ. Indeed, D(a) lifts through f to an open subscheme of W, it is the spectrum of R[1/a], and the terminal scheme is the spectrum of a universe lift of ℤ.

`exists_hasAwayNumerators` starts from finite generation of R[1/a] over ℤ and gives a finitely generated ℤ-subalgebra of R containing a and the numerators of a finite generating family of R[1/a]. For a finite family r : Fin n → R whose localizations R[1/r l] are all of finite type and any finitely generated ℤ-subalgebra C ⊆ R, `exists_isChartedSubalgebra_ge` combines these choices with C by a finite supremum. It gives a subalgebra A ⊇ C charted by r in the sense of `IsChartedSubalgebra`: finitely generated, containing all r l, with numerator data at each r l. This statement is ring-theoretic and assumes no scheme or covering condition.

The packaged statement announced in the module docstring, that the factorization W ⟶ Spec A is an open immersion with image the union of the standard opens, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/Exists.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isFiniteTypeOpenModel_opensRange_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
