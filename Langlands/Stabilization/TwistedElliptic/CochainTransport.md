# Transport on continuous degree-zero hypercohomology

Labesse (2004), §IV.1, p. 509, computes relative abelianized cohomology
by a complex of tori. Lemma IV.2.1, p. 513, uses invariance under inner
twisting. To compare torus models one can encounter a geometric map which
commutes with the Galois actions only up to homotopy. The following
calculation derives a map on the total cohomology of `TotalZero` for
precisely specified homotopies. Constructing them for given tori is a
separate question.

## Data and signs

Write the commutative groups additively here. For complexes
\(D=(A\xrightarrow{f}B\xrightarrow{g}C)\) and \(E\) in degrees
\(-2,-1,0\), `CoeffComplex.Transport` has a chain map \((a,b,c)\).
For \(\sigma\in\Gamma\), let \(D_\sigma p=\sigma p-p\sigma\) denote
the discrepancy on a coefficient map \(p\), using the target action
on the left and the source action on the right. Maps \(U_\sigma:B\to A'\)
and \(V_\sigma:C\to B'\) satisfy

\[
 D_\sigma a=U_\sigma f,\quad
 D_\sigma b=f'U_\sigma+V_\sigma g,\quad
 D_\sigma c=g'V_\sigma.
\]

For \((\partial U)_{\sigma,\tau}=\sigma U_\tau-U_{\sigma\tau}+U_\sigma\tau\)
and likewise for \(V\), the second homotopy \(W_{\sigma,\tau}:C\to A'\)
satisfies \(\partial U=-Wg\), \(\partial V=f'W\), and

\[
 \sigma W_{\tau,\upsilon}-W_{\sigma\tau,\upsilon}
 +W_{\sigma,\tau\upsilon}-W_{\sigma,\tau}\upsilon=0.
\]

Each family is locally constant when evaluated at a fixed argument.

## The induced map

`Transport.triples` sends \((x,y,z)\) to

\[
 \big(a x_{\sigma,\tau}+U_\sigma y_\tau+W_{\sigma,\tau}z,\quad
 b y_\sigma+V_\sigma z,\quad c z\big).
\]

`isCycle` checks local constancy of the mixed term by first fixing
\(y_\tau\) locally. It expands the target cocycle equations using the
identities above, substitutes the three source cocycle equations and
cancels in the commutative groups. For `boundary` the input of the
source differential is \((u,v)\). Expanding both sides gives the target
differential of \((a u_\sigma-U_\sigma v,bv)\), the pair `lower`.
Thus the homomorphism on cycles respects boundaries. `Transport.onH0`
is the resulting quotient homomorphism and `onH0_classOf` computes it
on a cocycle representative.
