# Change of normalization as a single Levi sum

`LeviProductStatement` gives the scalar chamber identity underlying
(2.5) and (2.6) of J. Arthur, *Canonical normalization of weighted
characters and a transfer conjecture* (1998), §2, pp. 5–6. Its application
to regularized quotients uses the presentation on pp. 7–9, including
Proposition 2.3 and Corollary 2.4. The Euclidean measures and induced
families are those of `GMFamilies`, as in Arthur, *An introduction to
the trace formula* (2005), §17, Lemmas 17.5 and 17.6.

Write \(a=\mathfrak a_M\) and use \(L\) in Lean for the subspace
\(\mathfrak a_L\subseteq a\). Given a subset \(A\) of the roots and
analytic germs \(p_\alpha\) at zero with value one, `scalarChambers` is
\[
 b_S(\Lambda)=\prod_{\alpha\in A\cap S}p_\alpha(\Lambda(\alpha|_a)).
\]
`rootsIn` selects the roots vanishing on \(L\). Compute
`leviCoefficient` using just these roots in both the root set and the
product, with the same space \(a\). For every parabolic \(Q\) of Levi
\(L\), the relative weighted limit formed with \(b_{Q\cup S}\) equals
this coefficient. In particular it is independent of \(Q\).

For a smooth chamber germ \(c\), let \(c^L\) denote `inducedFamily`,
which restricts the parameter to the dual of \(L\) and chooses a refining
chamber for each chamber of \(L\). With \(w\) denoting the weighted
value at zero and \(b_M^L\) the coefficient just defined, the identity is
\[
 w_M^G(bc)=\sum_{L\in\mathcal L(M)}b_M^L\,w_L^G(c^L).
\]
The statement includes the existence of the induced limits and the
limit on the left, each through the common domain of its denominators.

For opposite meromorphic pairs as in `AxisRatio`, `quotientShift` uses
the relative half shift of the regularized quotient on the imaginary
line through \(x\). The coefficients are then real analytic in \(x\).
The same sum with \(c=T(x)\) gives `canonicalWeight` for any family
satisfying `AnalyticChambers`, including at singular base parameters.
At regular parameters the product of quotients differs from the shifts
of the opposite-parabolic factors in (2.5) by a chamber-independent
factor tending to one. The interpretation of \(c^L\) as the normalized
trace for a representation induced to the Levi requires additional
representation theory.
