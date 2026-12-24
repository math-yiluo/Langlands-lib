# Sign under interchange of the radicals

Arthur, *A stable trace formula I. General expansions*, p. 42, defines
\(\rho_{Q\mid P}\) using the radical of \(\widehat P\) and that of the
opposite of \(\widehat Q\). Thus (3.7) uses the radical of the opposite of
\(\widehat Q\). If the weights indexed by a reference chamber instead
correspond to that chamber's own radical, one has to interchange the
weight choices at every root. This operation keeps the indexing chamber
fixed. It differs from changing the reference chamber in `OutsideReference`.

`radicalSign a L` is \((-1)^d\) with \(d=\dim(a\cap L^\perp)\).
`Satake.r_opposite` proves that this sign multiplies the coefficient when
the two systems have opposite local Euler blocks away from the omitted
places and opposite scales. Both systems are assumed to have products of
finite order. `Satake.r_inverse` deduces the rule for inverse weights using
unitarity of the Satake family and compatibility with conjugate transpose.
`finiteCoefficient_opposite` gives the corresponding identity on a finite
set of places with a common nonzero scale at each root.

The proof first uses conjugate reflection of a partial product. This
inverts the quotient of the conjugate normalizing ratio by the ratio.
Continuity of the analytic phases and agreement on punctured neighborhoods
extend the reciprocal identity across all exceptional parameters. Hence
the logarithmic derivative changes sign. `polynomial_scale` proves
homogeneity of degree \(d\) in those derivatives by `wall_degree` on the
Levi subsystem. This gives `partialCoefficient_opposite` and accounts for
the sign at every point. Reflection of the original Euler products supplies
the opposite products for `Satake.r_eq`. In the finite case,
`finiteCoefficient_eq_partial` reduces the calculation to multiplication
of the conjugate local ratios.
