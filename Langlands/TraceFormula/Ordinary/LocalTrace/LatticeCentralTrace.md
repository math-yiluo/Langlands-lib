# Central character pairing with a free lattice factor

Let \(N=\mathbb Z^J\) for finite \(J\), and let \(G\) be a locally compact
abelian topological group with a closed subgroup \(Z\) for which \(Q=G/Z\)
is compact. Fix a continuous character \(\zeta:Z\to S^1\), a weakly
regular left invariant Borel probability measure \(\mu\) on \(Q\) and
left invariant probability measure \(\nu\) on \(T=(S^1)^J\).

A `LatticeTorus.Test` consists of continuous functions \(f_n\) on \(G\)
with \(f_n(cx)=\zeta(c)^{-1}f_n(x)\) for \(c\in Z\) and bounds
\(|f_n(x)|\le C_n\) with \(\sum_n C_n<\infty\). The central subgroup
lies in the \(G\) factor of \(N\times G\). For a continuous character
\(\tau\) of \(G\) restricting to \(\zeta\), `transform` is
\[
 F(\tau,z)=\sum_{n\in N} a_n(\tau)\overline{\chi_n(z)},\qquad
 a_n(\tau)=\int_Q f_n(x)\tau(x)\,d\mu(xZ),\qquad
 \chi_n(z)=\prod_j z_j^{n_j}.
\]
The integrand descends to \(Q\). Its bound \(C_n\) proves
`summable_character`, hence continuity in the twist variable.
For two tests with transforms \(F,H\), `hasSum_integral_density` proves
\[
 \sum_{\tau|_Z=\zeta}\int_T F(\tau,z)\overline{H(\tau,z)}\,d\nu(z)
 =\sum_{n\in N}\int_Q f_n(x)\overline{h_n(x)}\,d\mu(xZ).
\]
Both sums of integrals of absolute values are finite
(`summable_integral_norm_density` and `summable_norm_orbital`).
The unordered character sum requires no countability hypothesis.

For the geometric estimate, restrict the product of the two summable
majorants to the diagonal. On each slice, the real part of the
`CompactTorus.hasSum_spectral` identity for \(f_n,f_n\) sums
\(|a_n(\tau)|^2\) over \(\tau\). The geometric estimate for this pair
and nonnegative summation give summability on
\(N\times\{\tau\in\widehat G:\tau|_Z=\zeta\}\).
Applying this argument to both tests controls the absolute integral
by `LatticeFourier.integral_norm_pair_le`. It also bounds the products
of their coefficients on the full product index set. Thus after
`LatticeFourier.integral_pair` performs the integral for each \(\tau\),
the two sums commute. Applying the compact identity for \(f_n,h_n\)
proves the displayed equality.

This calculation is derived from the diagonal convention in Arthur,
*A stable trace formula III*, §6, (6.2) and (6.4), with the sum and
twist integral of *On elliptic tempered characters*, §3, (3.5).
It applies to the indicated product coordinates with counting measure
on the lattice and on the compact quotient's translated dual. It does
not identify a general Levi's representations or weighted characters.
