# Smooth division from limits along walls

`RGroup.WeylWallDivisionStatement` concerns functions from a finite-dimensional real normed space $V$ to a finite-dimensional complex normed space $E$. Fix an open set $U$ and a finite indexed family of nonzero continuous real linear forms $l_i$ on $V$, allowing repetitions and proportional forms. Write
\[
  D(x)=\prod_{i\in s} \mathrm i\, l_i(x)
\]
for `imaginaryProduct s l x`. Let $\Omega$ be dense in $V$ and disjoint from all the walls $\ker l_i$ for $i\in s$.

Suppose $g$ is smooth on $U$ and $g(x)=D(x) f(x)$ on $U\cap\Omega$. For each $i\in s$, assume that on a dense subset of $U\cap\ker l_i$ the function $f$ has a finite limit as the variable approaches the point through $\Omega$. Then for every $p\in U$ there is a globally smooth $h:V\to E$ agreeing with $f$ on $\Omega$ near $p$. The conclusion leaves the values assigned to $f$ on the walls unrestricted.

This is a local, vector-valued variant of smooth division by hyperplanes in `Langlands.LinearAlgebra.GMFamilySmoothDivision`. The one-wall case of `smooth_factor_hyperplanes` can be applied repeatedly since the original quotient on $\Omega$ still supplies the limits after each cancellation. A smooth cutoff localizes the argument. The formulation allows denominators from interpolation on finite-dimensional fixed-vector spaces, where several differences of spectral parameters may vanish along the same wall.
