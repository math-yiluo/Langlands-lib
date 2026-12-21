# Real reductive structure from a matrix realization

`MatrixRealization.nonempty_realReductiveGroup` converts a topological embedding
of a group into real invertible matrices with transpose-stable image cut out by
polynomials in the matrix and inverse entries into a `RealReductiveGroup`.
This is a bridge between the two notions of polynomial equations in the Library.

Send a matrix \(a\) to the pair \((a,(a^{-1})^t)\). Projection recovers the
original embedding, and the product involution is positive by summing squares
of entries in the trace form. The equations \(a b^t=1\) on a pair \((a,b)\)
force \(b=(a^{-1})^t\). The given matrix and inverse coordinates are now
restrictions of linear functions on the product. Thus the common zero set in
the units of all ambient polynomial functions vanishing on the image equals
the image. This gives the required hull, stable under the involution by the
transpose hypothesis.
