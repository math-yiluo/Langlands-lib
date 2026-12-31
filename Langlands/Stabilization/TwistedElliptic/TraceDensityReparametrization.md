# Recognizing new trace-density parameters by their differential

`Chart.reparametrize` starts with a chart whose trace Gram determinant is
nonzero and a family through the identity continuous at the origin. Suppose
the represented family has strict differential equal to that of the chart
precomposed with a linear isomorphism. Then the family gives a chart on a
sufficiently small ball, also with nonzero Gram determinant.

The proof uses `Chart.exists_retraction` to recover coordinates from the
matrix entries near the identity. Applying the retraction to the family
produces a map with the prescribed invertible strict derivative. The strict
inverse function theorem makes this map an open embedding on a small ball.
On a smaller ball its composition with the original chart agrees with the
family, giving the required open embedding. Entrywise projection gives the
derivatives. The Gram determinant is multiplied by the square of the
determinant of the linear change of coordinates, preserving nonvanishing.
