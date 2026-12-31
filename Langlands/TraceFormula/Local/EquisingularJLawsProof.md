# Analytic laws of the twisted equisingular integral

`equisingularJLaws` proves [EquisingularJLawsStatement](EquisingularJLawsStatement.md)
for continuous complex characters. Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.1–2, pp. 184–186, assume the
character is unitary. The extension uses a bound on its modulus over
each compact target of the orbit map.

## Finiteness of ordinary orbital mass

Apply the reverse implication of
[`equisingularJConvergence`](EquisingularJConvergenceProof.md).
For an ambient twisted point $p=zs$ with Jordan data, let $H$ denote the
rational points of its neutral twisted centralizer. It suffices to prove
that for every compact $S\subseteq G(F)$ the given quotient measure satisfies

$$
 \nu\{Hx\in H\backslash G(F):x^{-1}p\theta(x)\in S\}<\infty .
$$

Take the identity component $J$ of the scheme centralizer of the
semisimple part $s$. By
`twistedCentralizerReductive` the map $j:J\to G$ is a closed embedding
and $J$ is connected reductive. The definition of `neutralPoints` gives
a rational lift $z_0$ of $z$. Since $z$ is unipotent in the ambient
group, `raoLogarithm` gives $X$ in the Lie algebra of $J$ with exponential
$z_0$ and nilpotent image under every representation differential.

Apply `raoLieStructure` to $J$. Its form is invariant under all rational
points and so under the rational points of any associated parabolic.
If $X=0$, use the trivial cocharacter, whose differential is zero by
evaluation at $1+\varepsilon$. Otherwise the same Lie structure theorem
gives a triple $(H,X,Y)$. By `raoCocharacter` a rational cocharacter has
Lie vector $H$, so the triple is adapted to it in the required normalization.
These data satisfy the hypotheses of
[`equisingularJRao`](EquisingularJRaoProof.md). This gives the required
finiteness for the original measure on $H\backslash G(F)$, even though
the logarithm and the grading were constructed in $J$.

## From ordinary mass to the weighted integral

The reverse implication uses the Jordan comparison map to put the Levi
point into the preceding ambient form. If $\omega$ is nontrivial on $H$,
the density is zero by definition. Otherwise
[`twistedOrbitModulus`](TwistedOrbitModulusProof.md) supplies a positive
integer $k$ and a continuous character $\xi$ such that

$$
 |\omega(x)|^k
 =\left|\frac{\xi(p)}{\xi(x^{-1}p\theta(x))}\right|.
$$

The denominator never vanishes, so compactness bounds the ratio.
[`equisingularJBounds`](EquisingularJBoundsProof.md) also bounds the
projected hull volume by controlling the conjugators modulo the Levi.
Together with finite mass these estimates give absolute integrability
of the density. Integration yields a complex linear form, and a single
integrable majorant for tests bounded by one on a fixed compact support
gives the supremum norm bound.

The same reduction supplies the remaining laws. Scaling the ambient and
subgroup Haar measures by $c$ and $d>0$ scales the quotient integral by
$c/d$. An element of the full rational Levi stabilizer acts by a
measure-preserving translation on the neutral quotient. It preserves the
orbit point and translates all the height vertices together. Thus only
the character contributes a scalar, and a scalar different from one
forces the integral to vanish.
