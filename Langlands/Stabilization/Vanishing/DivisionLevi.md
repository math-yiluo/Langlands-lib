# Levi subgroups for the unit group of a division algebra

J. Arthur, *A stable trace formula I. General expansions*, §9, p. 114, says that a
Levi subgroup $R$ of the quasi-split inner twist $G^*$ *comes from* the K-group $G$
if $R$ corresponds to a Levi subgroup $M$ of $G$ in the sense of Corollary 4.2 (p. 55)
and of [A13, §1]. In the Library this is `ComesFrom`, defined from `HasTransport` in
[LeviObstruction](LeviObstruction.md): some frame in the class of the quasi-split
twist carries the image of $R$ over the algebraic closure onto the base change of a
rational Levi subgroup (`IsLeviIn`) of some component of $G$. Theorem 9.1 and
Corollary 9.4 concern Levi subgroups that do not come from $G$. This module states the
failure of this correspondence for unit groups of division algebras, and in particular
for the diagonal torus of $\mathrm{GL}_2$ and the inner form $\mathrm{GL}_1(D)$ of a
quaternion division algebra $D$ over a number field. That example is not in Arthur's
text; it is the simplest case of the inner twists of $\mathrm{GL}(n)$ treated in
[A2, Theorem 14.2], which Arthur cites on p. 114.

## The components

For a basis $b$ of a finite-dimensional algebra $D$ over a field $K$,
`FiniteAlgebraUnits.groupScheme b` is the unit group scheme $\mathrm{GL}_1(D)$, whose
points over a $K$-scheme $T$ are the units of $\Gamma(T,\mathcal O_T)\otimes_K D$.
`UnitsComponents M b` says that the group of every component of the multiple group $M$
is isomorphic over $K$ to this group scheme. No condition on the frames or on the
derived groups and simply connected covers of the components is imposed.

## The general statement

`DivisionLeviStatement` takes a field $K$ of characteristic zero and a $K$-algebra $D$
with a finite basis $b$, such that every nonzero element of $D$ is a unit and $D$ is not
commutative. Let $M$ be a multiple group over $K$ with `UnitsComponents M b`, let $t$ be
any quasi-split inner twist of $M$, and let $r\colon R\to G^*$ be any homomorphism from a
commutative group scheme $R$ to the quasi-split component. The statement asserts
`¬ HasTransport t r`. It does not assume that $r$ is a Levi subgroup or that $G^*$ is a
general linear group.

The mathematical reason is the following. Let $P$ be a rational parabolic subgroup of a
component $\mathrm{GL}_1(D)$ and $N$ a rational Levi subgroup of $P$. Over $K$ the group
$P$ is the dynamic parabolic subgroup of a cocharacter defined over $K$. Since $D$ is a
division algebra, every split torus of $\mathrm{GL}_1(D)$ is central, so this cocharacter
is central and $P$ is the whole group. The unipotent radical of the reductive group
$\mathrm{GL}_1(D)$ is trivial over the algebraic closure, so $N$ is the whole group. If a
frame carried the image of $R$ onto $N$ over $\bar K$, the group of $\bar K$-points of
$\mathrm{GL}_1(D)$, the units of $\bar K\otimes_K D$, would be commutative. It contains
the units of $D$, which do not commute.

## The quaternion example

`diagonalLevi t e` is the diagonal torus `GeneralLinear.diagonalTorus (Fin 2)` of
$\mathrm{GL}_2$, a split torus of rank two, placed in the quasi-split component of $t$
through an isomorphism $e$ of that component with $\mathrm{GL}_2$.

`QuaternionLeviStatement` takes a number field $F$ and an $F$-algebra $D$ that is central
(`Algebra.IsCentral F D`), has a basis indexed by `Fin 4`, and in which every nonzero
element is a unit. Thus $D$ is a quaternion division algebra. Let $G$ be a global
K-group with `UnitsComponents G b`, let $t$ be a quasi-split inner twist of $G$ with its
local twists, and let $e$ identify its quasi-split component with $\mathrm{GL}_2$. The
statement asserts the following three facts.

1. `IsLeviIn (diagonalLevi t e)`: the diagonal torus is a Levi subgroup of a rational
   parabolic subgroup of $G^*$, for instance of the upper triangular Borel subgroup.
2. `¬ ComesFrom t (diagonalLevi t e)`: the diagonal torus does not come from $G$. This
   is the hypothesis of Theorem 9.1 and Corollary 9.4.
3. Let $v$ be a place such that every nonzero element of $F_v\otimes_F D$ is a unit, that
   is, $D$ ramifies at $v$. Then for every commutative group scheme $R$ over $F_v$ and every
   homomorphism $r$ from $R$ to the quasi-split component of the local twist at $v$,
   `¬ HasTransport (t.localTwist v) r`. In particular the diagonal torus does not
   come from the local K-group $G_v$, for every identification of the local quasi-split
   component with $\mathrm{GL}_2$.

The third assertion is the local input to the support argument of the example. In
(9.2) a term indexed by a tuple $(L_1,\dots,L_n)$ survives only if every transferred
constant term $(f_i')_{L_i'}$ is nonzero, and then each $L_i$ corresponds to a Levi
subgroup of $G_{v_i}$ (Arthur, pp. 117–118). Here $\mathfrak a_T^{G^*}$ has dimension
one, so a nonzero coefficient $e_T^{G}(L)$ forces exactly one $L_i$ to be
$\mathrm{GL}_2$ and the others to be $T$. When $V$ contains two places at which $D$
ramifies, one of them has $L_i=T$, and its transferred constant term vanishes.

The second assertion follows from the general statement over $F$, since a central
algebra of dimension four is not commutative. The third follows from the general
statement over $F_v$ applied to $F_v\otimes_F D$: every local component is the base
change of a global one by the surjectivity of the localization of indices, and the base
change of $\mathrm{GL}_1(D)$ is $\mathrm{GL}_1(F_v\otimes_F D)$.

## Scope

The module states these propositions and proves nothing. It does not construct a global
K-group with components $\mathrm{GL}_1(D)$, and it does not prove that a quaternion
division algebra over a number field ramifies at some place, or at an even number of
places. Nothing here uses Corollary 4.2, the Kottwitz characters
$\widehat\zeta_{G,v}$ or any arithmetic input: the failure of correspondence is stated
for the actual groups.
