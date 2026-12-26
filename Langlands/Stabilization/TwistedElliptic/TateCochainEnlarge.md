# Enlarging the splitting field of the Tate cochain

This statement concerns the cochains in the graph `TateImage` of
`Langlands.Stabilization.TwistedElliptic.GeometricCharacter`.

Let $F$ be a number field, $U$ a commutative group scheme over $F$, and
$F\subseteq E\subseteq E'\subseteq\overline F$ finite Galois extensions, with
compatible scalar towers $F\to E\to E'$ and $E\to E'\to\overline F$. Assume
that $U$ is split by $E$. Let $x\in X_*(U_E)$ have norm zero,
$\sum_{g\in\operatorname{Gal}(E/F)} g x=0$. Let $a$, $a'$ be 2-cocycles with
values in the idele classes representing the normalized fundamental classes
`fundamentalClasses F E` and `fundamentalClasses F E'`. Let
$b\colon\operatorname{Gal}(E/F)^2\to\mathbb I_E$ and
$b'\colon\operatorname{Gal}(E'/F)^2\to\mathbb I_{E'}$ be lifts of $a$ and $a'$
to ideles. `tateCochain` gives the two cochains
$$z_E(g)=\prod_{t}\mathrm{value}_E\big((gt)x,\ b(g,t)\big),\qquad
z_{E'}(h)=\prod_{t'}\mathrm{value}_{E'}\big((ht')x',\ b'(h,t')\big)$$
with values in `Classes U` $=U(\overline F\otimes_F\mathbb A_F)/U(\overline F)$,
where $x'$ = `cocharacterLattice.towerExtension F E E' U x` is $x$ viewed over $E'$.

`TateCochainEnlargeStatement` asserts that there is $m\in$ `Classes U` with
$$z_{E'}(\sigma|_{E'})=m^{-1}\,z_E(\sigma|_E)\,\sigma(m)\qquad
(\sigma\in\operatorname{Gal}(\overline F/F)).$$
This is the relation of `cohomologySetoid`: the inflated cocycles
$\sigma\mapsto z_E(\sigma|_E)$ and $\sigma\mapsto z_{E'}(\sigma|_{E'})$ define the
same class in $H^1(\operatorname{Gal}(\overline F/F),\ $`Classes U`$)$. So a
witness of `TateImage` at the splitting field $E$ can be moved to any larger
finite Galois field.

Mathematically, the cochains are the images of the Tate–Nakayama cup products
$u_{E/F}\cup x$ and $u_{E'/F}\cup x'$ under the evaluation maps
$C_E\otimes X_*(U_E)\to$ `Classes U`. The statement expresses their
compatibility with inflation. Under inflation from $\operatorname{Gal}(E/F)$ to
$\operatorname{Gal}(E'/F)$, the fundamental class $u_{E/F}$ maps to
$[E':E]\,u_{E'/F}$, while the norm-zero lattice element is unchanged. This is
the transition compatibility used to form the limit of the finite
Tate–Nakayama isomorphisms over splitting fields. The inflation property of the
fundamental classes is `FundamentalClass.Inflation` in
`Langlands.ClassFieldTheory.Global.FundamentalClassStatement`.
