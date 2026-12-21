# Rational twisted Levi decomposition and principal images

`Langlands.TraceFormula.TwistedParabolic.levi` proves
[`LeviStatement`](LeviStatement.md). The twisted decomposition and the
choice of the standard Levi translate follow the conventions of
Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`,
`1204.2888.tex` (SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`),
chapter 2, lines 4495–4533. The proof establishes uniqueness of the two
rational factors using the limit along a standard cocharacter.

## Principal images

For a closed immersion $j:H\to G$ of affine groups over a number field,
`map_principal_of_represented` compares the rational image of $j$ in
$G(\mathbb A)$ with the principal image of the sections of the subgroup
functor represented by $j$. The equality

$$
  \operatorname{principal}_G(j(x))=j_{\mathbb A}(\operatorname{principal}_H(x))
$$

follows from `basePointEquiv_comp` and `rational_naturality`. Every
rational coefficient point of $H$ comes from a section by surjectivity of
`basePointEquiv`. This gives both inclusions even though
`parabolicRationalImage` first forms a subgroup of the rational subgroup
of $G(\mathbb A)$. The three applications use the representing immersions
`Standard.parabolicHom`, `Standard.leviHom` and `Standard.unipotentHom`.

## Stability and the simultaneous normalizer

Fix the base point $\delta_0$ and write $\theta$ for its automorphism.
`standardCocharacter` presents the three standard functors at the given
index as $P=P(\chi)$, $M=Z_G(\chi)$ and $N=U(\chi)$. The empty index has
the original generic cocharacter as a standard cocharacter, so
`standardParabolicOrder` gives the containment of the minimal parabolic
in $P$.

By the [rational classification](RationalProof.md), nonemptiness of
$\widetilde P$ gives $\theta$-stability of $P$, the equality
$\widetilde P=P(F)\delta_0$, and invariance of its simple-root index.
The [based action](BasedProof.md) therefore preserves $M$ and $N$.
On a $\theta$-stable subgroup, preservation by the adjoint automorphism
at $g\delta_0$ is equivalent to preservation by conjugation by $g$.
Since $P$ normalizes $N$ on every test scheme, applying this to $g$ and
$g^{-1}$ shows that every point of $\widetilde P$ preserves $N$.

Suppose $g\in P(F)$ normalizes $M$ and write $m$ for its limit under
conjugation by $\chi$ at zero. Then $m\in M(F)$ by
`Dynamic.HasLimit.mem_centralizer`. On an arbitrary test scheme, take a
point $t$ of $\mathbb G_m$. Both $\chi(t)$ and $g\chi(t)g^{-1}$ belong
to $M$, so each is its own limit. Pulling back the limit of $g$ to the
test scheme and using multiplicativity and inversion gives another
expression for the second limit. Uniqueness by separatedness gives

$$
   g\chi(t)g^{-1}=m\chi(t)m^{-1}=\chi(t).
$$

Thus $g$ centralizes $\chi$. Conversely every point of $M(F)$ lies in
$P(F)$ and normalizes $M$. Intersecting $\widetilde P$ with the twisted
normalizer of $M$ now gives exactly $\widetilde M=M(F)\delta_0$.

## Right multiplication and order

`RationalSpace.right_chart` uses the commuting actions to write
$(m\delta_0)n=m\theta(n)\delta_0$. For $m\in M(F)$ and $n\in N(F)$,
the coordinate $m\theta(n)$ has limit $m$, since $\theta(n)$ has limit
one. Hence this coordinate lies in $P(F)$ and determines $m$ uniquely.
Cancellation and injectivity of the twist recover $n$. Conversely, for
$g\in P(F)$ with limit $m$, the point $m^{-1}g$ has limit one. Its inverse
image under $\theta$ belongs to $N(F)$ and supplies the second factor.

For $\widetilde P_J\subseteq\widetilde P_K$, nonemptiness passes to the
larger set. The order isomorphism from stable standard parabolics to
their rational normalizers reflects this inclusion to $P_J\le P_K$.
`standardParabolicOrder` yields $J\subseteq K$, then $M_J\le M_K$ and
$N_K\le N_J$. Taking the images of the Levi sections under the same left
chart gives $\widetilde M_J\subseteq\widetilde M_K$.
