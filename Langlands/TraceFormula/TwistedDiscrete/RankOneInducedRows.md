# Boundary eigenrows and the discrete trace in rank one

`HasRankOneInducedRows` is an internal sufficient condition for applying the rank-one
truncation argument. Start at a compact open level with orthonormal discrete eigenrows
whose closed span contains the fixed residual space. The invariant representatives
must have exponential constant terms in the sense of `HasRankOneBoundaryValue`.
For the row with eigenvalue $s_j$ write $r_j>0$ for its decay rate and $b_j$ for
its boundary value. The rates have a common upper bound $d_0$ at that level.

The additional input is a family $z_j$ in a second representation, fixed by the
same level, with the same pairwise inner products as the $b_j$. Each $z_j$ is a
smooth eigenrow for the same projected frame with eigenvalue $s_j+r_j^2$.
This condition is formulated for an arbitrary representation to separate the
spectral estimate from the construction of normalized induced sections. It
assumes the shifted eigenvalue equation.

`HasRankOneInducedRows.boundarySpectrum` takes a strongly continuous unitary
action trivial on the canonical split centre with Hilbert–Schmidt tests and a
spanning frame. The orthogonality assertion follows from
`HasHilbertSchmidtTests.gramBound`. For $R\ge1$ and $|s_j|\le R$ one has

$$
 |s_j+r_j^2|\le R+d_0^2\le (1+d_0^2)R.
$$

Applying the same lemma at this enlarged radius yields a space containing all
these $b_j$ of dimension at most $C(1+d_0^2)^kR^k$. The estimate allows
dependence and zero boundary values. The enlarged radius is at least one, so
its square also bounds the shifted eigenvalues from above as required in
`HasRankOneBoundarySpectrum`.

`canonicalTraceClass_of_rankOneInducedRows` applies the boundary spectrum
criterion in relative rank one with a maximal compact and an adapted frame.
It suffices to realize the rows at each compact open level contained in that
maximal compact. The rate bounds may vary with the level.
