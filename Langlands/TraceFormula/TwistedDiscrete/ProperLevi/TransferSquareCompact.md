# Change of compact in the transfer square

An inducing form transported by a rational automorphism is naturally finite
under the transported archimedean compact. To compare standard operators we
need forms for the compact used in their expansions.

Let $P=MU$ be the parabolic presented by `Y`, let $K$ be the compact of
its induction datum, and let $L$ be another maximal compact giving Iwasawa
coverage for $P$. Write $v_{\lambda,L}(g)$ for the product of $v(g)$ and
the exponential of the $L$-height paired with $\lambda$.
For a square-integrable inducing form $v$ for $L$, `compactChange` gives a
right translation $t$, finitely many square-integrable inducing forms $u_i$
for $K$, and complex linear functionals $\ell_i$ such that

$$
v_{\lambda,L}(gt)=\sum_i e^{\ell_i(\lambda)} (u_i)_{\lambda,K}(g)
$$

for every parameter and every $g$. In particular the coefficients are all
one at zero. This is an identity of inducing functions before integration.

## Proof

The argument adapts the change of presentation in
`squareIntegrableEisensteinStandardization` to two specified compacts.
The standard family of the maximal split torus and generic cocharacter of
`Y` has a standard parabolic $P_I$ indexed by the given set of simple roots.
Its parabolic and Levi images agree with those of `Y`. The isomorphisms
induced by these equalities respect the Levi inclusions, as one sees by
composing with the common embedding in the ambient group. Uniqueness of the
unipotent radical identifies the two radical images. Thus both compacts
still give Iwasawa coverage, and `squareIntegrablePresentationTransport`
puts $v$ in the standard presentation.

Choose an infinite adelic element conjugating the archimedean factor of
$L$ onto that of $K$, and use its image $t$ in the adeles.
`StandardParabolicFamily.squareIntegrableCompactTwistComparison` gives the
finite identity in this presentation. It cuts the translated form according
to the finitely many values of the height difference and preserves square
integrability on every piece. Applying the inverse presentation isomorphisms
returns the pieces to `Y`. Finally `IsIwasawaCompact.parameterTwist_restrict_of_comp_eq`
identifies both twists with those at the parameter restricted along
$P_I\simeq P$. Precomposition by that linear restriction yields the displayed
functionals on the original parameter space.
