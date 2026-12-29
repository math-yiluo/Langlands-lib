# From a relative transport to independence of the degree-one index

`RelativeLiftStatement` is an internal sufficient condition for
`ResolutionIndexStatement` of `EllipticIndexInputs`. For a connected
reductive \(G\) over a number field, an automorphism \(\theta\) and a
quasi-semisimple rational point \(p\), it asks for a `RelativeLift`
between any two torus resolutions \(R,S\) of the stable centralizer
inclusion. The existence of the lift is left open here.

## Data on the ambient torus

The relative complex of `TorusResolution` is
\[
 S_{\mathrm{sc}}\xrightarrow{f}T_{\mathrm{sc}}
 \xrightarrow{v r} V .
\]
Work with adelic classes throughout. Take a transport \(\phi\) of this
complex from \(R\) to \(S\) as in `CochainTransport`, with coefficient
maps \((a,b,c)\) and corrections \((U,Y,W)\), where \(Y=\phi.V\).
The two shifted complexes of `EllipticIndex` also involve the ambient
torus \(T\). To compare them, `TorusResolution.RelativeLift` adds
a homomorphism \(t:T_R\to T_S\) and homomorphisms
\(Z_\sigma:T_R\to S_{\mathrm{sc},S}\), locally constant in \(\sigma\)
at each argument. The four maps \(a,b,c,t\) must be bijective.

The added equations are obtained by extending the transport identities
across the factorization \(v r\). First one requires
\[
 t r_R=r_S b,\quad v_S t=c v_R,\quad Z_\sigma r_R=U_\sigma.
\]
The discrepancy of \(t\) and the product law for \(Z\) must satisfy
\[
\begin{aligned}
 \sigma(t(y)) &= t(\sigma y)\,
       r_S\big(f_S(Z_\sigma(y))\,Y_\sigma(v_R y)\big),\\
 \sigma(Z_\tau(y)) &= Z_{\sigma\tau}(y)/
       \big(W_{\sigma,\tau}(v_R y)\,Z_\sigma(\tau y)\big).
\end{aligned}
\]
These are identities on classes. The definition does not require a
specific choice of geometric conjugator.

## Shifting the transport

`RelativeLift.stable` uses \((a,t,c)\) and corrections
\((Z,r_S Y,W)\) on \([S_{\mathrm{sc}}\to T\to V]\). Its first
action identity follows from \(Z_\sigma r_R=U_\sigma\).
The identity on \(T\) is the discrepancy equation, and the one on \(V\)
follows by factoring \(v_S r_S\). The correction identities use the
product law for \(Z\), the product law for \(Y\) followed by \(r_S\),
and the original identity for \(W\).

`RelativeLift.ambient` uses \((b,t,1)\) on
\([T_{\mathrm{sc}}\to T\to 1]\). Its only nontrivial correction is
\[
 P_\sigma(y)=f_S(Z_\sigma(y))\,Y_\sigma(v_R y).
\]
In `actAmbientU` the factor \(f_S(W_{\sigma,\tau}(v_R y))\)
in the action on \(Y_\tau(v_R y)\) cancels the denominator contributed
by the action on \(Z_\tau(y)\). Thus
\(\sigma(P_\tau(y))=P_{\sigma\tau}(y)/P_\sigma(\tau y)\).

Finally, `RelativeLift.comparison` uses \(Y\) as the homotopy in
`ShiftedComparison`. The last compatibility equation is exactly the
product law for \(Y\) solved for \(f_S(W_{\sigma,\tau}(z))\).
`RelativeLift.d_eq` now follows from the induced isomorphism of
cokernels. `resolutionIndex_of_relativeLift` applies this calculation
to a lift supplied by `RelativeLiftStatement`.
