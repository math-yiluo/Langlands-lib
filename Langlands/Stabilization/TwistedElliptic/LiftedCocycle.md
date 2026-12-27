# Cocycle calculations for lifted conjugation

`Langlands.Stabilization.TwistedElliptic.LiftedCocycle` isolates the elementary group calculations
behind `AdelicPair.Factors` and its defects. They are derived from the conventions of
`AdelicAbelianization`, motivated by the connected enlargement in Labesse (2004), IV.2, p. 513.
The results are conditional on the indicated properties of the lifts and the toral subgroups.

Write \({}^\sigma x\) for the action of \(\Gamma\) on each group. We have stable and ambient maps
\(\rho:C\to H\), \(\pi:C'\to H\), and a compatible lift \(\ell:C\to C'\).
For the toral maps write \(s:S\to C\), \(j:T\to C'\) (`tsc`), \(i:T'\to H\) (`tT`),
\(f:S\to T\) and \(r:T\to T'\) (`rr`), with \(\ell s=jf\) and \(\pi j=ir\).
Here \(S,T,T'\) are commutative. We denote the output of lifted conjugation by
\([h]y\) on either cover. Lean uses relations `L` and `M` for these lifts and records the
laws used by each lemma separately. The stable action need only be defined on a subgroup
\(K\subset H\) containing the toral factors and the image of \(\rho\).

## The cycle identities

Consider the factorizations and defects
\[
 x=\pi(X)i(t),\qquad x({}^\sigma x)^{-1}=\rho(k_\sigma)b_\sigma,\qquad b_\sigma=i(q_\sigma),
\]
\[
 k_{\sigma\tau}=k_\sigma[b_\sigma] ({}^\sigma k_\tau)s(d_{\sigma,\tau}),\qquad
 X=\ell(k_\sigma)[b_\sigma] ({}^\sigma X)j(w_\sigma).
\]
`end_mul_apply` expands the action of a product. Cancelling the middle terms in the
product of two discrepancies gives `discrepancy_mul`. Projecting the equation for
\(k_{\sigma\tau}\) and substituting in that product gives `toral_mul`,
\[
 b_\sigma{}^\sigma b_\tau=\rho(s(d_{\sigma,\tau}))b_{\sigma\tau}.
\]
Consequently, the composite lift on the left acts by the lift of \(b_{\sigma\tau}\)
followed by inner conjugation by \(s(d_{\sigma,\tau})\) on the stable cover, or by
\(\ell(s(d_{\sigma,\tau}))\) on the ambient cover. Uniqueness identifies these outputs.
`stable_cocycle` expands \(k_{\sigma\tau\upsilon}\) with both associations, using that
\([b_\sigma]\) fixes the image of \(s\). Cancellation and injectivity of \(s\) give
\[
 {}^\sigma d_{\tau,\upsilon}d_{\sigma,\tau\upsilon}
 = d_{\sigma\tau,\upsilon}d_{\sigma,\tau}.
\]
`ambient_cocycle` instead expands the equation for \(X\) twice, using compatibility
of the two lifts through \(\ell\) and that \([b_\sigma]\) fixes the image of \(j\).
Comparison with the single expansion for \(\sigma\tau\) and injectivity of \(j\) give
\({}^\sigma w_\tau w_\sigma=f(d_{\sigma,\tau})w_{\sigma\tau}\).
Finally `toral_action` projects the equation for \(X\), compares with the discrepancy,
and uses injectivity of \(i\) to obtain \({}^\sigma t=q_\sigma^{-1}r(w_\sigma)t\).

## Comparing choices at the same point

Assume the preimages of the toral subgroup under \(\pi\) and \(\rho\) lie in the images
of \(j\) and \(s\), respectively. Comparing two factorizations of the same \(x\) shows
that \((X')^{-1}X\) and \((k'_\sigma)^{-1}k_\sigma\) project into that subgroup.
Thus `cover_change` gives \(X=X'j(v)\) with \(r(v)=t't^{-1}\), and `stable_change`
gives \(k_\sigma=k'_\sigma s(u_\sigma)\) pointwise.

The new toral factor is \(b'_\sigma=\rho(s(u_\sigma))b_\sigma\). The corresponding lift
therefore differs by inner conjugation. Substitution in the two defect equations,
cancellation of the common factors and injectivity of the toral embeddings give
`stable_change_defect` and `ambient_change_defect`, respectively,
\[
 d_{\sigma,\tau}^{-1}d'_{\sigma,\tau}={}^{\sigma}u_\tau u_\sigma/u_{\sigma\tau},\qquad
 w_\sigma^{-1}w'_\sigma=f(u_\sigma){}^\sigma v/v.
\]
These are algebraic identities. No local constancy or existence of adelic decompositions
is assumed beyond the input equations of the individual lemmas.
