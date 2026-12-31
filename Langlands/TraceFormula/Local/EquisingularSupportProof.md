# Uniform control of the support in Iwasawa coordinates

`equisingularSupport` proves `EquisingularSupportStatement`. The argument
uses the parabolic chart at the base index. Write \(i,j\) for its two
inclusions and \(U\) for its unipotent radical on rational points.

## Inversion on the radical

`solve_apply` treats a map \(f:F^d\to F^d\) and an invertible linear
map \(D\) preserving a decreasing filtration \(W\) from \(F^d\) to zero.
Assume
\[
 f(a+v)-f(a)-Dv\in W_{k+1}\qquad(v\in W_k).
\]
To recover \(x\) from \(z=f(x)\), start at \(a_0=0\) and iterate
\[
 a_{n+1}=a_n+D^{-1}(z-f(a_n)).
\]
The inverse preserves each \(W_k\) by finite dimensionality. Thus
\(x-a_n\in W_k\) implies \(x-a_{n+1}\in W_{k+1}\). A repeated
subspace costs no iteration. Induction on \(k\) gives
\(x-a_n\in W_k\) whenever \(n+\dim W_k\ge d\). In particular
\(a_d=x\), even when the filtration depends on auxiliary parameters
and its length is unbounded. `continuous_solve` proves continuity of each
iterate by continuity of matrix inversion at invertible matrices.

Use `LeviCoordinates.expCoordinates` and write \(E:F^d\to U\) for the
exponential chart. At a Levi point \(y\), denote the linear action of
the inverse of \(\operatorname{Ad}(j(y))\) on these coordinates by \(B_y\).
Take
\[
 f_y(v)=E^{-1}\big(E(-B_yv)E(v)\big),\qquad D_y=1-B_y .
\]
This is the chart commutator, and the filtered group law gives precisely
the required error term. The inverse twisted adjoint action is jointly
continuous by its formula in the ambient rational group. Evaluating on
the coordinate basis gives continuity of the matrix of \(D_y\).
`compact_radical` now bounds \(u\) in a compact set whenever
\((y,\operatorname{commutator}_y(u))\) lies in a fixed compact set on
which \(\det D_y\ne0\). The bound is the image of that set under the
continuous reconstruction using \(d\) iterations.

## Nonvanishing and conjugacy

`radical_fixed` maps an infinitesimal fixed point in the radical into the
ambient fixed tangent space. By `fixedTangent` and equisingularity it
comes from the Levi. Cancelling the parabolic inclusion and taking the
Levi coordinate on the dual numbers shows that this point is trivial.
Thus \(\det D_p\ne0\).

`intertwine` uses the chart calculation of
`ParabolicChart.exists_adU_intertwiner` in `ParabolicJacobian`.
The action at \(m^{-1}p\) intertwines the inverse actions at \(p\)
and \(m^{-1}p\tau(m)\). In exponential coordinates this is an invertible
linear intertwiner, giving determinant invariance in `det_conj`.

## Compactness and the test function

Choose a closed neighborhood of \(\det D_p\) avoiding zero. The determinant
at any nearby point and at every twisted Levi conjugate of that point
lies in this neighborhood. In an Iwasawa decomposition \(x=i(m)uk\),
`ParabolicChart.conj_iuk` expresses the orbit point using the conjugated
Levi coordinate and its commutator at \(u\). If the orbit point belongs
to the compact target, this pair lies in `ParabolicChart.conjPreimage`,
a compact set by the closed product embedding. Intersect it with the
closed determinant condition and apply `compact_radical`. Multiplying the
resulting compact set by the compact subgroup bounds \(uk\).

Apply this bound to the support of the test function. If either test
value can be nonzero, write \(x=i(m)g\) with \(g\) in the fixed compact
set. A central translation by \(z\) then multiplies the orbit point on
the left by \(g^{-1}i(z)g\). By compactness these multipliers lie
simultaneously in the neighborhood of left invariance supplied by
`eventually_forall_mul_eq`. This proves the second assertion for every
conjugator.
