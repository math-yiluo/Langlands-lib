# Integration over unitary lattice twists

Let \(J\) be finite. Write \(N=\mathbb Z^J\), \(T=(S^1)^J\) and
\(\chi_n(z)=\prod_{j\in J} z_j^{n_j}\). For \(a\in\ell^1(N)\) set
\[
 A(z)=\sum_{n\in N}a(n)\overline{\chi_n(z)}.
\]
This is `LatticeFourier.series`. The inverse in the character fixes the
coordinate convention on the dual torus. `hasSum_series` gives pointwise
absolute convergence via the majorant \(|a(n)|\), and `continuous_series`
uses the same bound for uniform convergence.

For any left invariant probability measure \(\mu\) on \(T\) and a second
such sequence \(b\) with transform \(B\), `integrable_pair` and `integral_pair`
give integrability and
\[
 \int_T A(z)\overline{B(z)}\,d\mu(z)
   =\sum_n a(n)\overline{b(n)}.
\]
Indeed the summands after expanding the second factor have integrated
norm \(\|A\|_1 |b(n)|\). The Bochner integral therefore commutes with the
series. `TorusFourier.torusFourierCoeff_tsum` identifies the integral
of \(A\chi_n\) with \(a(n)\) in the probability normalization.
Taking \(b=a\) gives `integral_norm_sq`. Applying
\(|A||B|\le |A|^2+|B|^2\) before integration gives `integral_norm_pair_le`,
which bounds the absolute integral by the sum of the two squared
coefficient norms.

This is a derived Fourier calculation for the continuous parameter in
the spectral measure of Arthur, *On elliptic tempered characters*, §3,
(3.5), and the diagonal pairing in *A stable trace formula III*, §6,
(6.4). It treats the case where the twist coordinates are dual to a
free lattice with counting measure. The identification of a group's
twisting parameters and its stabilizer factors is separate.
