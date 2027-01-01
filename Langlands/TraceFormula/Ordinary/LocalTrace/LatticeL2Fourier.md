# Fourier pairing on a lattice times a compact abelian group

Let $Q$ be a compact Hausdorff abelian topological group with weakly regular
left-invariant Borel probability measure $\mu$. Use the coefficient convention
$c_\chi(h)=\int_Q h(x)\chi(x)\,d\mu(x)$ of `CompactTorus.trace`.
`CompactTorus.coefficient` applies this expression to a function on $Q$.
For $h,k$ representing $L^2$ classes, `hasSum_coefficient` proves

$$
 \sum_{\chi\in\widehat Q} c_\chi(h)\overline{c_\chi(k)}
 =\int_Q h(x)\overline{k(x)}\,d\mu(x).
$$

Indeed, `inner_vector_toLp` computes the inner product with the vector of
the inverse character by passing to almost everywhere representatives.
The orthonormality and dense span proved in `CompactTorusFourier` give the
Hilbert basis identity for these vectors.

## Lattice variable

For a finite index type $J$ put $N=\mathbb Z^J$ and $U=(S^1)^J$. Let
$f_n,g_n$ be square-integrable functions on $Q$ indexed by $n\in N$.
For both families assume summability over $n$ of the integrals of the
norm and of the squared norm. `LatticeL2.transform` is the function

$$
 F(\chi,z)=\sum_{n\in N} c_\chi(f_n)\overline{z^n}
 \qquad (\chi\in\widehat Q,\ z\in U).
$$

Write $G$ for the transform of $g$. The density is $F\overline G$.
For left-invariant Haar probability $\nu$ on $U$, `hasSum_integral_density`
and `summable_integral_norm_density` give

$$
 \sum_\chi\int_U F(\chi,z)\overline{G(\chi,z)}\,d\nu(z)
 =\sum_n\int_Q f_n(x)\overline{g_n(x)}\,d\mu(x),
 \qquad \sum_\chi\int_U |F(\chi,z)\overline{G(\chi,z)}|\,d\nu(z)<\infty.
$$

With a Borel measurable space on $\widehat Q\times U$, `integral_density`
expresses the same equality and integrability using `LatticeTorus.orbitMeasure`,
which places a copy of $\nu$ at each compact character.

The derivation adapts `LatticeCentralTrace` to functions with possibly
unbounded compact slices. The $L^1$ bounds ensure absolute summability of
the coefficients for each fixed character. Compact Parseval on each slice
and the squared norm sum give joint square summability in $(n,\chi)$.
Thus products of paired coefficients are absolutely summable by the sum
of the two squares. `LatticeFourier.integral_pair` selects equal lattice
indices, and absolute summability allows the exchange of sums. The bound
`LatticeFourier.integral_norm_pair_le` controls the absolute integrals.
Continuity along each orbit and discreteness of the compact dual allow
`LatticeTorus.integrate_orbits` to combine the integrals.
