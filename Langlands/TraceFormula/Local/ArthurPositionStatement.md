# Centralizers in general position

`Langlands.TraceFormula.Local.ArthurPositionStatement` formulates the centralizer
assertion in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, printed p. 186, immediately after (2)
(`moeglin-waldspurger-2016-twisted-stabilization-1`). It specifies a neighbourhood
in which avoiding the restricted root walls suffices. This file states the result.

## The adjoint action in split coordinates

Let \(F\) be a nonarchimedean local field of characteristic zero. Use the affine
locally finite type group schemes \(M,G\) and twisted Levi coordinates in
`X : ArthurData θ τ R a T`. Write \(i:M\to G\) for the inclusion given by
`levi ≫ incl` in the base parabolic, and write \(j\) for the twisted chart
`X.A.point`. Put \(c(t)=\texttt{X.cen}\ t\) for \(t\in (F^\times)^T\).
Let \(S\) consist of the nonzero restrictions of the roots in \(R\) to the
real space \(a\). For \(\alpha\in S\), use the integral exponent vector
`X.χ α` to evaluate the character \(\chi_\alpha(t)\).

`ArthurData.HasAdjointWeights` requires all these vectors to be nonzero. With
\(A(p)=\operatorname{Ad}(j(p))\) on \(\mathfrak g\) and \(B(p)\) the twisted
adjoint operator on \(\mathfrak m\), it requires
\[
 A(c(t)p)\,di=di\,B(p)
\]
for all \(p,t\). It also asks for linear maps
\(\pi_\alpha:\mathfrak g\to\mathfrak g\) satisfying
\[
 \bigcap_{\alpha\in S}\ker\pi_\alpha\subseteq \operatorname{im}di,
 \qquad
 \pi_\alpha A(c(t)p)=\chi_\alpha(t)A(p)\pi_\alpha .
\]
The maps are indexed by all vectors of \(a\) and constrained only on \(S\).
These relations give the part of the split adjoint weight decomposition needed
here. Indeed, for the split torus of the twisted Levi with centralizer \(M\),
the zero weight space is \(\mathfrak m\). The projections to the nonzero weight
spaces commute with \(A(p)\) because the torus is central in \(M\) and fixed
by the twist. Its action on each such space supplies the displayed scalar.
The relations are explicit hypotheses. The logarithmic height identity of
`ArthurData` alone does not specify this action on \(\mathfrak g\).

## Assertion and origin of the neighbourhood

For each \(p\in M(F)\), the twisted Levi centralizer has a smooth affine model.
Eventually as \(t\to 1\) within `offRootWalls R a F X.χ`, the ambient centralizer
of \(j(c(t)p)\) also has such a model. For **every** pair of these models its
ambient identity component factors through \(M\) (`EquisingularAt`), and
\[
 G_{j(c(t)p)} = i(M_p)
\]
as subgroup functors of \(G\), with subscripts denoting neutral centralizers.
This concerns all test schemes. It does not assert equality of the possibly
disconnected full centralizers. The separate `ArthurApproachStatement` addresses
nontriviality of this filter under the nonzero character hypothesis.

The choice of neighbourhood comes from the finite spectrum of \(A(p)\).
A nonzero projected component of a fixed tangent vector would force
\(\chi_\alpha(t)^{-1}\) to be an eigenvalue. Near the identity this leaves only
the eigenvalue one, excluded by \(\lvert\chi_\alpha(t)-\chi_\alpha(t)^{-1}\rvert_F
\ne 0\). The first displayed relation then identifies the fixed space with the
image of the fixed space of \(B(p)\). In characteristic zero smoothness of closed
subgroup intersections allows this Lie comparison to detect containment between
connected subgroups. This is the algebraic general-position step of the
perturbation formula. Convergence of the sum in (2) is a separate assertion.
