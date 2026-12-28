# Recovering local coordinates from matrix entries

For a `TraceDensity.Chart` over a complete nontrivially normed field
\(K\), `Chart.differential` assembles its entrywise derivatives into
one continuous linear map \(D:K^d\to M_n(K)\). We use the operator
norm on matrices. The product rule for finite families of coordinates
and the continuous linear identification of arrays with matrices give
`differential_strict`, the strict derivative assertion at zero for
\(x\mapsto M(c.\mathrm{param}(x))\).

The tangent matrices \(T_i\) are precisely the images of the standard
basis vectors, so \(Dx=\sum_i x_i T_i\). Taking traces against \(T_j\)
shows that the \(j\)-th entry of the Gram matrix times \(x\) is
\(\operatorname{tr}(T_j Dx)\). Consequently a nonzero Gram determinant
implies that \(D\) is injective.

`exists_retraction` uses this criterion to obtain a local inverse on
the parametrized image with strict derivative defined on the entire
matrix space. Choose a linear left inverse \(L\) of \(D\), continuous by
finite dimensionality. The projected parametrization
\(\varphi(x)=L(M(c.\mathrm{param}(x)))\) has strict derivative the
identity. Apply the strict inverse function theorem to \(\varphi\)
at zero and compose the resulting local inverse with \(L\). This gives
a function \(g\) with strict derivative \(L\) at \(M(1)\) satisfying
\(g(M(c.\mathrm{param}(x)))=x\) near zero.

This construction extracts the coordinate recovery needed to differentiate
group products and changes of chart from the hypotheses in `AdelicTransport`.
