# Trace nondegeneracy from the weights of a split torus

Let \(G\) be a connected reductive group over a separably closed field
\(k\) of characteristic zero. For a closed matrix embedding \(\rho\),
`traceRadical_eq_bot_of_isSepClosed` proves that the form
\((X,Y)\mapsto\operatorname{tr}(d\rho(X)d\rho(Y))\) has zero radical.

The proof uses `torus_factor_of_trace_eq_zero` and the infinitesimal
coordinates of a standard split torus. For a coordinate vector \(v\)
its tangent matrix has the form
\[
   \sum_m a_m P_m,\qquad a_m=\sum_i m_i v_i .
\]
Here \(m\) runs over a finite set of integral weights and the \(P_m\)
are pairwise orthogonal idempotents. `torus_differential` obtains this
formula by evaluating the integral powers of the infinitesimal units in
`tangentMatrix_splitTorus_weight_sum`.

For every rational linear functional \(f:k\to\mathbb Q\), use as a
second tangent vector the one with coordinates \(f(v_i)\), viewed in
\(k\). Its coefficients are \(f(a_m)\) by integrality. The trace of the
product vanishes by the radical hypothesis. Each `multiplicity` \(r_m\)
is the rank of \(P_m\), hence its trace after casting to \(k\). Thus
\(\sum_m (r_m f(a_m)) a_m=0\). Applying \(f\) gives
\(\sum_m r_m f(a_m)^2=0\) over \(\mathbb Q\).
`sum_projectors_eq_zero` concludes that each nonzero projector has
coefficient zero, since it has positive rank and rational linear
functionals separate points. The tangent matrix vanishes, and injectivity
of the differential of a closed embedding finishes the proof.
