# Restriction of rational support on a relative Siegel set

Let $G$ be connected reductive over a number field, with a maximal split
torus and a minimal pair defined by a generic cocharacter. Fix a based
automorphism $\theta$ preserving the pair and transporting the standard
subgroups. Write $\sigma$ for its permutation on the simple roots
$\Delta$. Use the minimal height for an Iwasawa compact $K$ and the
bijective restriction to the split torus.

Fix compact Siegel factors $C$ with subgroup $K$, a compact set
$\Omega$ in the adelic group, and $r\in\mathbb R$.
`Adelic.SiegelSupportStatement` asks for $c>0$ with the following
property for every union $J$ of $\sigma$-orbits. Take a norm-one point
$y$ in the product of the two compact factors, the positive real torus
and $K$. This is `siegelSet` with empty chamber index. On $H=H_0(y)$
require only $\alpha(H)\ge-r$ for $\alpha\in J$. Suppose
$$
z\,y^{-1}d\,\theta(ny)\in\Omega,\qquad
d\in P_J(F),\quad n\in N_J(\mathbb A_F),\quad z\in\mathfrak A_G.
$$
Then both conclusions must hold.

* $|\alpha(H)-(\sigma\alpha)(H)|\le c$ for every $\alpha\in\Delta$.
* For every $R\subseteq J$ such that $\alpha(H)>c$ throughout
  $J\setminus R$, the rational element $d$ lies in $P_R(F)$.

The first bound allows the choice of a whole orbit of large roots from
one sufficiently large root. The second restricts the rational sum
when comparing the two kernels indexed by $J$ and $J$ with that orbit
removed. The constant is independent of the adelic radical variable.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 6503–6614 for the Bruhat argument with large simple roots and
9610–9639 for restricting the sum in §9.1. This formulation asks for
an additional orbit bound and uses the height inequalities directly
in place of conditions on truncation parameters. The compact set is
in the left chart, with $z$ accounting for central averaging.
