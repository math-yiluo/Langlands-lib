# Changing the splitting field of a norm-zero tensor cocycle

Let $E\subseteq E'$ be finite Galois extensions of $F$ with $U_E$ split.
Write $H=\operatorname{Gal}(E/F)$, $G=\operatorname{Gal}(E'/F)$ and
$\pi:G\to H$ for restriction. Write $C_E$ for the idele class group
and $X_E$ for the cocharacter lattice over $E$. The comparison uses
the idele class map $\iota:C_E\to C_{E'}$ and extension of cocharacters
$\tau:X_E\to X_{E'}$.

The tower isomorphism for base change identifies $U_{E'}$ with the base
change of $U_E$, so the latter splitting persists (`isSplitTorus_tower`).
Extension of cocharacters is bijective over a splitting field.
`latticeTower` makes it a linear equivalence over the lifted integers.
If $E,E'$ lie in the algebraic closure, `tensorValue_tower` proves that
evaluation after $\iota\otimes\tau$ agrees with evaluation at $E$. By
tensor induction it suffices to lift one idele class to an idele and
apply `ideleValue_inclusion`. `restrictNormal_restrictNormal_tower`
identifies the composite restriction of an absolute automorphism with
its restriction to $E$.

Take normalized cocycles $a,a'$ representing the chosen fundamental classes
at $E,E'$. `fundamentalClasses_inflationLaw` extracts the inflation law
from the specification of this family. In additive notation
`toCocycle₂_inflation` gives a cochain $\beta$ satisfying
$$
\iota(a(\pi g,\pi h))=[E':E]\,a'(g,h)+g\beta(h)-\beta(gh)+\beta(g).
$$
The multiplier is the order of the kernel of $\pi$, by the Galois
degree formula and multiplicativity of degrees. Restriction is surjective.
Both maps intertwine the actions along $\pi$, by
`ideleClassInclusion_relativeIdeleClassAut` and
`cocharacterLattice.towerExtension_galois`. The upper lattice is finite
free since $U_{E'}$ is split, and `fundamentalTate` supplies the Tate
class condition for $a'$.

These are the inputs to `Tate.inflateNormZero`. For $x\in X_E$ of
$H$-norm zero, denote the cochain `Tate.normZeroCochain` by $z_{a,x}$.
The resulting `normZeroCochain_tower` gives a single
$v\in C_{E'}\otimes X_{E'}$ with
$$
(\iota\otimes\tau)z_{a,x}(\pi g)-z_{a',\tau x}(g)=gv-v
\qquad(g\in G).
$$
Thus the degree factor in the comparison of fundamental classes
disappears in the comparison of these degree-one classes.
