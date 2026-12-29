# Comparing the shifted complexes of two torus resolutions

Labesse, *Stable twisted trace formula: elliptic terms* (2004), I.2
and IV.1, describes the independence of the abelianized complex from
the choice of torus and uses the order of a degree-one cokernel in the
elliptic index. This module gives a sufficient cochain criterion for
independence of that order in `EllipticIndex`. The criterion and its
reduction are internal to the model of `CochainTransport`.

## The two squares

For a resolution \(R\), apply adelic classes to the complexes
\[
 D_R=[S_{\mathrm{sc}}\xrightarrow{r f}T\xrightarrow{v}V],
 \qquad E_R=[T_{\mathrm{sc}}\xrightarrow{r}T\to 1].
\]
Write \(j_R=(f,\mathrm{id},1)\) for `shiftedInclusion`. These complexes
are in degrees \(-2,-1,0\), so their total degree zero computes the
degree-one groups used in `TorusResolution.d`.

For resolutions \(R,S\) of the same inclusion, a
`TorusResolution.ShiftedComparison` gives transports \(\phi:D_R\to D_S\)
and \(\psi:E_R\to E_S\) with bijective coefficient maps. The underlying
coefficient maps commute with the two inclusions. For the corrections
of the transports one also specifies homomorphisms
\(Y_\sigma: \mathrm{Classes}(V_R)\to\mathrm{Classes}(T_{\mathrm{sc},S})\)
locally constant in \(\sigma\) at each argument. Suppressing the class
functor, their identities are
\[
\begin{aligned}
 U^\psi_\sigma(y)&= f_S(U^\phi_\sigma(y))\,Y_\sigma(v_R y),\\
 V^\phi_\sigma(z)&=r_S(Y_\sigma(z)),\\
 f_S(W^\phi_{\sigma,\tau}(z))&=
  \sigma(Y_\tau(z))\,Y_\sigma(\tau z)/Y_{\sigma\tau}(z).
\end{aligned}
\]
Here the superscript distinguishes a correction \(V^\phi\) from the
torus \(V_R\). The proof assumes a comparison and applies to any inclusion
for which both resolutions and that comparison are given.

## From the correction to the cokernel

`CoeffComplex.Transport.onH0_comm` treats a general square of two maps
and two transports. At a cycle \((a,b,c)\), the third cycle equation gives
\(\tau c=g(b_\tau)c\), where \(g\) is the last differential of the source.
Substituting this equality into the correction identities shows that
the image along the first transport and then the second map equals the
image along the other path times the boundary of
\((\sigma\mapsto Y_\sigma(c),1)\). Its three coordinates are
\[
 \left(\frac{\sigma(Y_\tau(c))\,Y_\sigma(c)}{Y_{\sigma\tau}(c)},
       f_{\rm target}(Y_\sigma(c)),1\right).
\]
Here \(f_{\rm target}\) denotes the first differential of the final
complex. Passing to the quotient kills this boundary.
`ShiftedComparison.onH0_comm` specializes the result to \(j_R,j_S\),
using triviality of the last ambient coefficient.

By `CoeffComplex.Transport.onH0_bijective` from `TransportBijective`, both
transports give bijections on total degree zero. Surjectivity on the
stable side and commutativity identify the ambient image of
\(\operatorname{range}H^0(j_R)\) with \(\operatorname{range}H^0(j_S)\).
`ShiftedComparison.cokernelEquiv` descends the ambient isomorphism
along these subgroups. Taking `Nat.card` gives `ShiftedComparison.d_eq`
without a finiteness hypothesis.
