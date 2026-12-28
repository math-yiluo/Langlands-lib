# Cocharacter coordinates over semilinear algebras

Let $E/F$ be a field extension in a universe $u$ and $T$ a commutative group
scheme over $F$. For a cocharacter $\nu$ of $T_E$ and a commutative
$E$-algebra $A$ with compatible $F$-structure, `WeilGm.cocharacterValue`
sends a unit $u\in A^\times$ to the point $\nu(u)\in T(A)$. This module proves
three properties of this evaluation, for fields in an arbitrary universe and
for arbitrary coefficient algebras.

**Additivity.** When $T_E$ is split, `evalEquiv` identifies
$A^\times\otimes X_*(T_E)$, with the tensor product over the lifted integers,
with $T(A)$. It is built from `TorusPointsTensor.tensorPointEquiv` on
$\operatorname{Spec} A$, the unit coordinate of $\mathbb G_m$ and the affine
base change comparison `Lie.affineBaseChangeEquiv`. On pure tensors it is
cocharacter evaluation (`evalEquiv_tmul`), so additivity of the tensor product
in the second factor gives `cocharacterValue_add`:
$(\nu+\nu')(u)=\nu(u)\,\nu'(u)$.

**Semilinearity.** Let $f\colon A\to B$ be an $F$-algebra map with
$f(e\cdot 1_A)=\sigma(e)\cdot 1_B$ for some $\sigma\in\operatorname{Gal}(E/F)$.
Then `cocharacterValue_semilinear` gives $f(\nu(u))=(\sigma\nu)(f(u))$, with no
splitting hypothesis. On spectra, the square relating $f$ and $\sigma$ makes
$\operatorname{Spec} f$ a map over $E$ once the structure of the source is
changed by $\operatorname{Spec}\sigma$. The unit on that test scheme is
unchanged by the change of structure and pulls back to $f(u)$, and
`transportCocharacter_points_left` projected to $T$ gives the formula.
`cocharacterValue_semilinear_of_eq` gives the same formula for a cocharacter
$\nu'$ with a hypothesis $\sigma\nu=\nu'$.

**Towers.** For a tower $F\subseteq E\subseteq M$ of fields and a commutative
$M$-algebra $C$ with compatible $F$- and $E$-structures,
`cocharacterValue_towerExtension` shows that evaluating the extension
`cocharacterLattice.towerExtension F E M T ν` of $\nu$ to $M$ at a unit of $C$
gives the same point of $T(C)$ as evaluating $\nu$ itself. The extended
cocharacter is the base change of $\nu$ along $E\to M$ transported through
the tower isomorphism of base changes. The proof compares underlying scheme
morphisms: the tower isomorphism followed by the first projection of the
pullback is the iterated first projection, and the base-changed cocharacter
evaluated at the unit of $C$ over $M$ is $\nu$ evaluated at the same unit over
$E$, by `cocharacterLattice.baseChange_points`.

The first two parts follow `Langlands.Stabilization.Elliptic.AdelicLocalization`,
whose statements are for fields in `Type`. The third follows
`Langlands.GroupScheme.cocharacterLattice.cocharacterValue_towerExtension`,
which takes the coefficient ring to be the top field $M$ itself.
