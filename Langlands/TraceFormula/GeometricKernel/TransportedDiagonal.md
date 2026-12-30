# Commuting conjugates of a diagonal matrix

Let \(D=\operatorname{diag}(d_i)\) be a fixed finite diagonal matrix
over a field \(k\). `transportedDiagonal g d` is \(g^{-1}Dg\).
If the matrices obtained from a family of invertible \(g\)'s commute
pairwise, `finite_range_transportedDiagonal` proves that only finitely
many different matrices occur. This gives a finiteness criterion for
conjugates of a split cocharacter evaluated in a matrix representation.

The proof first shows that any pairwise commuting collection of
idempotents in a finite-dimensional algebra is finite. The subalgebra
they generate is commutative and Artinian, so its prime spectrum is
finite. The idempotents correspond to clopen subsets of this spectrum.

In the coordinates given by \(g\), commuting with \(D\) requires the
entries between different labels to vanish. Replacing every label by
its image under any fixed function preserves this commutation. Applied
to both matrices of a commuting pair, this shows that for each \(i\)
the conjugates of the projection onto the \(d_i\)-eigenspace commute
pairwise. They are idempotent and so have finite range. Finally,
`transportedDiagonal_eq_iff` says that two transported diagonals are
equal precisely when the change of coordinates has no entries between
different labels. Equality of the finitely many projections gives this
condition even when the labels repeat.
