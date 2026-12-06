# Determinant-twisted local traces in matrix coordinates

`KappaLocalTraceCoordinatesStatement` identifies the twisted distribution on a
local group with the determinant-twisted distribution on
\(\mathrm{GL}_n(K)\) via a measure-preserving topological group isomorphism
\(d\). Suppose \(\rho\) and \(\pi\circ d\) are equivalent admissible
representations, and a nonzero operator \(A\) satisfies
\(\rho(g)A=\kappa(\det d(g))A\rho(g)\). Then there is a \(\kappa\)-intertwiner
\(B\) for \(\pi\) such that the trace of \(\rho(f\circ d)A\) is the trace of
\(\pi(f)B\) for every Schwartz–Bruhat function \(f\).

The proof conjugates \(A\) by the representation equivalence. Surjectivity of
\(d\) carries the covariance identity to the matrix group, while injectivity
of conjugation preserves nonvanishing of the operator. Conjugation preserves
the finite-rank trace, and the final change of variables uses
`twistedDistribution_pullback_groupIso`. In the spectral side of the
Henniart–Herb comparison (§8.10), this passage reads a local factor of the
adelic determinant multiplier on the matrix representation.
