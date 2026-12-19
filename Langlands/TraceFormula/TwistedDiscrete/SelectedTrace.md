# Trace estimates and fixed vectors in selected discrete classes

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1203–1206, take traces on the genuine discrete spectrum and restrict to vectors fixed by the outside compact subgroup after character selection. This module isolates the analytic steps for a general set `S` of actual isotypic subspaces of an isometric Hilbert representation `ρ`. Its `space S` is the closed span of these subspaces. The approximation criterion below is a sufficient condition derived from `traceClassFiniteRankApproximation` for use with integrated operators.

## Scalar approximation criterion

Write \(L_k f(y)=f(k^{-1}y)\). For a closed invariant subspace \(D\), `translateSpace ρ D f` consists of the \(x\in D\) such that
\[
\sum_i c_i L_{k_i}f=0\quad\Longrightarrow\quad\sum_i c_i\rho(k_i)x=0
\]
for every finite family of scalars and group elements. The premise is pointwise equality. `HasTranslateEstimate ρ μ D f` asks for integrable approximants \(a_n\), a natural number \(d\), and nonnegative real constants \(B,C\) such that the corresponding spaces are finite dimensional with
\[
\dim_{\mathbb C}\operatorname{translateSpace}(a_n)\le B(n+1)^d,
\qquad \int |f-a_n|\,d\mu\le C(n+1)^{-d-2}.
\]
Integrability of \(f\) is a separate hypothesis. When its own translate space is finite dimensional, `hasTranslateEstimate_of_finite` uses the constant sequence.

For a left invariant measure and almost everywhere strongly measurable orbits, `action` integrates \(f(g)\rho(g)\) on each vector. Given a linear isometric equivalence \(U\), `compressed` is the compression of \(\rho(f)U\) to \(D\). Left translation moves through the integral as \(\rho(k)\). Orthogonal projection onto \(D\) commutes with the action. Thus the range of the compression satisfies the translate relations, giving the rank bound for each approximant. The isometry of \(U\) and contractivity of projection give the operator norm error bound by the scalar integral. Applying the finite rank approximation theorem gives `traceClass`.

## Restriction and summation

For a subgroup \(K\), `fixedTrace` takes the trace after compression to `fixedIn ρ D (K : Set G)`. If \(f\) is left \(K\)-invariant, even the compression to \(D\) has range in \(D^K\). The trace of a trace-class operator agrees with the trace on a closed subspace containing its range. Passing from the copy of \(D^K\) inside \(D\) to that in the ambient space gives `fixedTrace_eq`. If \(U\) preserves \(D\), `maps_fixed` shows directly that \(\rho(f)U\) takes \(D\) into \(D^K\), so the compression there is a restriction.

`trace_eq` applies these results to `space S`. `separation` turns a family of expansions as fixed-vector trace plus remainder into `DiscreteTermSeparation`. This leaves the expansion on fixed vectors as an input. Under twist covariance and `DiscreteTwistedTraceStatement`, `hasSum_fixed` also expresses the full trace as a convergent sum over the selected classes fixed by `twistImage`. The integrated action commutes with every bounded intertwiner by linearity of integration. Each class inherits trace class by compression, so its summand can be evaluated on its own fixed vectors. The estimates and the choice of spectral characters for a particular automorphic representation remain separate mathematical inputs.
