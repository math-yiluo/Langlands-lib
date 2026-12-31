# Support forced by the zero endoscopic family

`ellipticStabilizationSupport` proves `EllipticStabilizationSupportStatement`, an implication from the simultaneous elliptic identity. The argument tests that identity directly and uses neither a global transfer existence assertion nor an expansion in special pairs.

Suppose a neighbourhood $U$ of the adelic image of a rational elliptic point $p$ contains no $z\delta$ with $z$ in the fixed positive split centre and $\delta$ admitting a special prenorm locally everywhere. Choose a representative system containing $p$ and a test supported in $U$, nonnegative in real part and positive in real part at $p$, using `gamma_mem` and `test_near` in `EllipticTraceDetection`.

For every special datum, `specialSpaceStatement` and `Enlargement.locallyEverywhere_iff` give a transporter at every endpoint. Thus the test at each translated endpoint vanishes. In `matches_zero` this makes the integrand for every translated admissible pair identically zero. The zero function on each endoscopic central form is a test in every chart. All its translates, stable orbital integrals and stable sums vanish. In particular the matching condition holds at every required conorm simultaneously.

`trace_vanish` specializes the assumed statement to the trivial character. The existence clauses supply the measures and an endoscopic system. Applying the formula with this zero family gives vanishing of the elliptic trace and summability of its rational terms. The latter is exactly the summability needed in `trace_pos`, which makes the real part of the same trace strictly positive. This contradiction proves the neighbourhood assertion.

`ellipticStabilizationSupport_one` specializes to the elliptic identity element and a trivial fixed positive split centre. In this case the translate can be omitted.
