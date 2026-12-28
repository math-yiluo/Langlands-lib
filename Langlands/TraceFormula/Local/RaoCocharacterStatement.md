# The rational cocharacter of an $\mathfrak{sl}_2$-triple

Let $G$ be an affine group scheme locally of finite type over a field $k$
of characteristic zero. Suppose $H,E,F$ form an `IsSl2Triple` in
`RationalLie.Space G`. In particular $[E,F]=H$, $[H,E]=2E$ and
$[H,F]=-2F$. Then there is a $k$-homomorphism
$\chi:\mathbb G_m\to G$ with `Lie.cocharacterLieVector χ` equal to $H$.
The normalization uses the tangent point $1+\varepsilon$ at the identity
of $\mathbb G_m$.

This is an internal lemma for the unipotent factor of the equisingular
integral of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, pp. 185–186. Applied to a nonzero nilpotent
logarithm $E$ in the connected centralizer of the semisimple part, it
turns the triple in `RaoLieStructureStatement` into the cocharacter
and triple required by `EquisingularJRaoStatement`. The zero logarithm
admits the trivial cocharacter separately.

The reason the cocharacter can be defined over $k$ is that in a faithful
closed matrix realization the diagonal member has an eigenbasis over $k$
with integer weights. These weights give a diagonal cocharacter of the
matrix group. Its inverse image of the closed subgroup has full tangent
space, hence is all of $\mathbb G_m$ by smoothness in characteristic zero
and connectedness of $\mathbb G_m$. The assertion concerns this one
cocharacter and requires no choice of a homomorphism from $\mathrm{SL}_2$.
