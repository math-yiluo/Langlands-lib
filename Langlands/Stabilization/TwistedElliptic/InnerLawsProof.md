# Structural laws for inner abelianization

`innerLaws` proves `InnerLawsStatement` from
[SpecialBracketReduction](SpecialBracketReduction.md). The statement collects
the group identities used to compute the effect of right translation on a
transporter class in Labesse, *Stable twisted trace formula, elliptic terms*
(2004), §V.3, pp. 525–526. The proof `TorusResolution.innerLaws` works for
an arbitrary stable model with torus resolution in the given chart.

Write $L$ for the quasi-split group and $\pi:C_G\to L$ for the composite
of the simply connected cover of the derived subgroup and its inclusion.
We work over $\mathbb B=\bar F\otimes_F\mathbb A_F$.

## Conjugation and tori

`ambientConj_action` applies the connected subgroup case of
`liftedConjugation` to the identity inclusion of $L$. Its centralizer is
the centre of $L$ and the image on points is the full group. This gives
existence, uniqueness, both product laws, conjugation by cover points
and Galois equivariance. The projection formula is
`LiftedConjugation.project`. A geometric central point pulled back to
$\mathbb B$ stays central, so every local conjugator fixes it.

For `ambientConj_torus` let $k$ be a local conjugator for $s\in T(\mathbb B)$,
where $T$ is the maximal torus of the resolution. On the covering scheme
$s\pi(k)^{-1}$ is central, so belongs to $T$ by its description as a
centralizer (`R.centralizes`). Hence $\pi(k)$ lies in $T$, and `R.preimage`
puts $k$ in the covering torus. Conjugation by $k$ fixes this torus.

## Central points, factorization and descent

Centrality is preserved by pullback, in particular under a Galois
automorphism of $\bar F$. For the converse issue of lifting centrality,
`isCentralPoint_of_cover` applies `Enlargement.commute_lift_of_semisimple`
to the identity of the semisimple group $C_G$. If $\pi(c)$ is central,
then conjugation by $c$ agrees with the identity after projection.
Cancellation through the central isogeny gives commutation with all
sections of $C_G$.

`geometricCoverFactorization` writes $x=\pi(X)z$ with $z$ central, so
$x\pi(X)^{-1}=z$. On geometric adeles `wideCoverTorus` supplies the
factorization into a cover point and a torus point. Finally the origin
cancels in `D.linearPart`, leaving $\psi(g)$ on extended adelic points.
By `psiAdelic_action_extend` we have
$\sigma(\psi(g))=u_\sigma^{-1}\psi(g)u_\sigma$ with the geometric factors
embedded diagonally. Multiplication by $u_\sigma$ on the left gives the
required descent identity.
