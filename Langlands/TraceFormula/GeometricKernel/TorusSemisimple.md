# Points of tori are semisimple

The field and the finite splitting index of the torus lie in the same arbitrary universe. Each matrix representation still has a finite ordinal as its index.

This module proves that rational points of split tori, and over an algebraically closed field
the images of rational points of maximal tori, satisfy `IsSemisimpleSection`
(`Langlands.TraceFormula.GeometricKernel.PointJordan`): they are semisimple in every matrix
representation. Classically, every representation of a split torus is diagonalizable
(A. Borel, *Linear algebraic groups*, 2nd ed., GTM 126, Proposition III.8.4).

## Matrix lemmas

- `isSemisimple_toLin'_diagonal`: a diagonal matrix is semisimple. It is killed by the product
  of the distinct factors `X - z` over its diagonal entries `z`, a separable polynomial
  (`Module.End.isSemisimple_of_squarefree_aeval_eq_zero`).
- `isSemisimple_toLin'_of_mul_eq`: if `M C = C D` for an invertible `C` and `D` is
  semisimple, then `M` is semisimple (`LinearEquiv.isSemisimple_iff`).

## Points

- `isSemisimpleSection_splitTorus`: every rational point `x` of the split torus
  `splitTorus (Spec F) I` is semisimple in every representation `ρ`.
  `GeneralLinear.CocharacterDiagonal.exists_diagonalizingMatrix` gives one invertible matrix
  `B` and weights `w` such that `B` conjugates `ρ` at every point into the diagonal matrix of
  the values of the characters `w`. At `x`, this writes `ρ(x) C = C D` with `D` diagonal.
- `isSemisimpleSection_of_isSplitTorus`: the same for a group isomorphic to a split torus
  (`IsSplitTorus`), transporting along the isomorphism with `IsSemisimpleSection.map`.
- `isSemisimpleSection_of_isMaximalTorus`: over an algebraically closed field, if
  `j : T ⟶ G` is a maximal torus, then `t ≫ j.hom.hom` is semisimple for every rational point
  `t` of `T`. The torus `T` is split (`IsTorus.isSplitTorus_of_finiteGaloisSplitting` with
  `torusFiniteGaloisSplitting`), and `IsSemisimpleSection.map j` transports semisimplicity to
  `G`.
