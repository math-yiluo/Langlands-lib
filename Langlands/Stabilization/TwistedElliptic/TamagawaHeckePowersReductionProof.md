# From power traces to paired polynomial tests

`kottwitzHeckePowersReduction` proves the [reduction to spherical
powers](TamagawaHeckePowers.md) for any universe of number fields. The input
is `KottwitzHeckePowersStatement`. In particular, construction of the two
commuting operator pairs and arithmetic matching of the proper terms are
hypotheses of this implication.

## A common diffuse law

`HasLaurentMoments.exists_law` takes the pushforward of the probability
measure by the multiplier \(h\). For a point \(c\) of the interval, the
section at \(y\) of its inverse image lies among the roots on the unit circle
of \(p(X)-cX^d\). The strict degree inequality makes this polynomial nonzero.
The section is finite, so its circle measure vanishes. Integration of section
measures and absolute continuity give zero mass to the whole inverse image.
The change-of-variables formula gives the prescribed moments \(m_k\).

## Simultaneous expansion of the traces

`power_trace_hasSum` works on a separable complex Hilbert space. Put
\(S=T^*T\). It is self-adjoint and compact since it is trace class.
Commutation of \(T\) with the symmetric operator \(H\) implies commutation of
\(T^*\) with \(H\). Thus \(H\) preserves every eigenspace of \(S\).

* `basis_on_block` chooses an orthonormal eigenbasis for the restriction of
  \(H\) to each nonzero-eigenvalue block of \(S\), which is finite dimensional.
  On the zero block it chooses any Hilbert basis. There \(T\) vanishes by
  \(\langle Sx,x\rangle=\|Tx\|^2\).
* `adapted_basis` uses the compact spectral theorem and
  `orthogonal_span_sigma_eq_bot` to join these bases to a Hilbert basis.

For each resulting vector \(e_i\), take the eigenvalue \(s_i\) of \(H\) on
that vector or take zero on the zero block. Positivity and the norm bound
put the eigenvalues in \([0,1]\). Commutation gives
\(TH^k e_i=s_i^k T e_i\) also on the zero block, including at \(k=0\).
The real diagonal entries \(c_i=\Re\langle e_i,T e_i\rangle\) are absolutely
summable by `operatorTraceBasis`. The same trace theorem for \(TH^k\),
which is trace class by bounded precomposition, now gives
\[
  \Re\operatorname{Tr}(TH^k)=\sum_i c_i s_i^k.
\]
The basis index embeds in the natural numbers by separability. Extension
by zero supplies sequences on all of \(\mathbb N\) independent of \(k\).

## A diagonal on the group

In `real_diagonal_of_kernel` the reference measure \(\mu\) on the group
can be any finite Borel measure. For a continuous compactly supported \(g\),
use `twistedKernel` with the identity automorphism. Local finiteness gives
continuity of the kernel and pointwise finite support in the discrete
subgroup index on the diagonal. Each row descends to a continuous compactly
supported function on the left quotient. It is square integrable for the
pushforward of \(\mu\), so pulling back gives a square integrable row for
\(\mu\) itself. The operator is Hilbert–Schmidt because it is trace class.
`memLp_uncurry_of_isHilbertSchmidt` gives square integrability on the
product from the rows and the given integral representation. Now
`traceClassContinuousKernelDiagonal` supplies integrability on the diagonal
and the trace identity. Taking real parts preserves the series and integral.

## Normalization and polynomial combination

Choose the domains provided by each level's `IsCovolume` field. On each
adelic group use the measure of the level pushed forward from the top
subgroup and restricted to its chosen domain. Semisimplicity on both sides
uses `QuasiSplitInnerForm.isSimplyConnected_model` on the second side.
`GaugeLevel.strip_eq_of_semisimple` identifies the real mass of each
restriction with its own strip volume \(t\). Positivity of \(t\) rules out
infinite mass. The Borel space is second countable, giving separability of
its \(L^2\). No rescaling of the domain measure occurs.

Write \(P_{b,n}(X)=(1-(X-b)^2)^n=\sum_{k\in I}w_kX^k\) using
`peak_expansion`. `GaugeLevel.HasPowerTrace.to_tests` takes
\(f=\sum_{k\in I}w_k\Re g_k\), a continuous compactly supported real test.
The finite combination preserves pointwise summability and integrability
of the diagonal. It gives \(f(1)=\sum w_km_k=\int P_{b,n}\,d\mathrm{law}\)
and the fixed spectral expansion \(\sum_i c_i P_{b,n}(s_i)\). Subtracting
the constant \(f(1)\) leaves an integrable remainder with integral
\[
  \sum_{k\in I}w_k(t m_k+r_k)-t\sum_{k\in I}w_km_k
    =\sum_{k\in I}w_kr_k.
\]
The same polynomial coefficients, law and sequence \(r_k\) work on both
sides, proving equality of the integrated remainders.
