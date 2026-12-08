# Restriction coefficient isolation after the positive average

Let \(L/K\) be cyclic of degree \(d\), take \(\mathrm{GL}_m\) over \(L\)
for \(m>0\), and choose an \(L\)-split torus with injective, finite-index
restriction of rational characters. Start with a compact upper adelic
set whose component at a finite place is regular elliptic. The local restriction map
there must agree on rational matrices with restriction of
scalars over the base field followed by localization.
`cyclicInductionAdelicOrbitIsolation` gives a compact clopen
cutoff in the lower characteristic coefficients that contains
the coefficients of the selected rational restriction. The selected
upper rational point is regular elliptic over \(L\) and its restriction
is regular semisimple over \(K\).
For a test supported in the original compact set and satisfying
the cutoff wherever it is nonzero, every rational point with a norm-one
conjugate where its positive average is nonzero has the prescribed
restriction characteristic polynomial over the base field.

The compact support bound for the positive average retains the
finite-place components. In adelic matrix coordinates it therefore
satisfies the hypotheses of `cyclicInductionRationalOrbitIsolation`.
The resulting upper rational representatives are conjugate to
Galois conjugates of the chosen representative. Both operations
give conjugacy of their restrictions over the base field and
preserve the restriction characteristic polynomial.

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), §§8.4–8.7, pp. 174–175, use an
auxiliary-place localization with fixed central character. The coefficient
cutoff and positive-torus average give a norm-one version of this
localization. Theorem 7.7, p. 168, groups upper classes under the same
lower conjugacy class.
