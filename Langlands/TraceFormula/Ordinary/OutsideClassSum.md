# The theta expansion of a Hecke character

For a number field \(K\), fix a Hecke character \(\chi\), a unitary additive
character of the adeles trivial on \(K\), and its local components with
self-dual measures at finite places. Use presentations of the archimedean
components of \(\chi\). Write \(Z(s)\) for `Theta.zetaIntegral`, the integral
of the adapted Gaussian times the archimedean character and \(N^{s-1}\)
over the mixed space. Put \(w=|\mu(K)|\), the torsion order of the units.

`Theta.classSum_order` gives entire functions \(P,Q\) of finite order and
a right half-plane on which \(Q(s)\ne 0\) and

\[
  P(s)=w Z(s)\,\mathrm{finiteMellin}(\chi,s)\,Q(s).
\]

There the finite local factors have product `finiteMellin χ s`, and the
real parts of all the shifted archimedean arguments in the local Gaussian
integrals are positive.

The proof uses `HeckeAssembly.exists_thetaData` for the chosen representatives
of the ideal classes. For the upper tail, the primal coefficients are bounded
by one and supported on the associated fractional ideal. For the lower tail,
the finite support of the additive conductor gives the corresponding lattice
support and uniform bound for the Fourier coefficients. Apply
`exists_thetaSeries_decay_cone` and `exists_thetaSeries_inv_decay_cone` to
the two Gaussians. The power bound for `mixedCharFun` and the logarithmic
moment estimates of `OutsideTheta` give finite order of both Mellin tails.

The class weights are finite products of constants times exponentials raised
to integer powers, so `classFactor_order` follows by moving the power into
the exponent. The scaling constant is common to all classes.
`Theta.sum_cleared` now gives \(P,Q\). On a common right half-plane the
archimedean integral converges and the finite divisor series is absolutely
summable. `HeckeAssembly.sum_classFactor_mul_M` identifies the class sum
with \(w Z(s)\,\mathrm{finiteMellin}(\chi,s)\).

This is a growth estimate derived from the unfolding in
`Langlands.Global.Hecke.HeckeClassMellin` for use with the outside ratios in
Arthur, *A stable trace formula I*, §3, (3.7)–(3.10) and Lemma 3.2.
