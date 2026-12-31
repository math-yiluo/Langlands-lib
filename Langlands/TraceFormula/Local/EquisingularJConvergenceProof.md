# The ordinary orbital measure criterion

`equisingularJConvergence` proves `EquisingularJConvergenceStatement`, an
internal reduction for the first case of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1 (2016), II.1.1–2, pp. 184–186.

## Necessity

Fix the data on the ordinary orbital measure side. By van Dantzig's theorem
choose a compact open subgroup $K$ of $G(F)$. The construction `whole`
takes the single full parabolic with Levi $G$, with zero heights in a
zero-dimensional real vector space. Universe lifts of a singleton and the
empty coordinate set make this specialization available at the same universe
levels as the assumed analytic laws. Use the product volume in zero coordinates,
which has total mass one.

Write $p=zs$ as in the hypothesis. Membership of $z$ in the image of the
neutral centralizer of $s$ supplies its lift. Take the same semisimple model
in the Levi and ambient spaces and the identity comparison of their neutral
centralizers. This gives the required Jordan data. The inclusion of the
neutral centralizer of $p$ itself verifies equisingularity.

The lemma `density_one` evaluates the quotient density. With trivial character
the first factor is test evaluation on the twisted orbit. The convex hull of
the heights is the whole zero space, hence the second factor is one. For
compact $S$, the product $SK$ is compact and open, hence clopen. Its
characteristic function `Hecke.TestFunction.characteristic` is a locally
constant test of compact support. It equals one on $S$ since $1\in K$. The inverse
image of $S$ lies inside the set where the norm of the density is at least
one. Integrability from the analytic laws gives this set finite measure.

## Sufficiency

Let $p=zs$ now denote a point in the Levi chart. If $i$ is the Levi
inclusion and $j$ the chart for its twisted space, then
$j(p)=i(z)j(s)$. The commutative square in the Jordan data places $i(z)$ in
the rational neutral centralizer of $j(s)$. Restriction of each matrix
representation along $i$ proves unipotence by `map_unipotent`. Thus the
ordinary finiteness hypothesis applies in $G$ to $j(p)$ with the same
centralizer model and quotient measure used by the weighted integral.

If the character is trivial on the rational neutral centralizer of $j(p)$,
`twistedOrbitModulus` bounds its modulus above every compact orbit support.
Together with ordinary finiteness this gives the third sufficient condition
of `equisingularJBounds`. Otherwise `weightedOrbit` is identically zero,
which gives the second sufficient condition. The resulting three estimates,
together with the unconditional scaling and vanishing parts of that theorem,
give all five assertions of `EquisingularJLawsStatement`.
