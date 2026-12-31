# The full centralizer obstruction for Arthur’s sum

`Langlands.TraceFormula.Local.arthurVanishing` proves
[`ArthurVanishingStatement`](ArthurVanishingStatement.md). Let $F$ be a
nonarchimedean local field of characteristic zero. Let $p$ represent the
twisted Levi point, $i$ be the Levi embedding on rational points, and
$\omega:G(F)\to\mathbb C^\times$ be a character. Suppose some $z\in M(F)$
satisfies

$$
z^{-1}p\,\tau(z)=p,\qquad \omega(i(z))\ne 1.
$$

Then `arthurSum` vanishes at every torus parameter, including points on the
root walls. If $\chi_\alpha\ne 0$ for each nonzero restricted root $\alpha$,
`arthurWeightedJ` also vanishes. This is the vanishing in the remark after
formula (2) of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, p. 186. The source takes the perturbation in general
position. The pointwise conclusion on the walls uses the formula defined in
[`ArthurWeighted`](ArthurWeighted.md) on the whole torus.

## Translation on a quotient

Let $A$ be a second-countable locally compact Hausdorff group with left Haar
measure $dg$, and $H$ a closed subgroup with two-sided Haar measure $dh$.
Let $\nu$ be a compatible quotient measure as in `OrbitMeasure`. Suppose $g$
normalizes $H$ and $g^n\in H$ for some $n>0$. The homeomorphism `translate`
sends $Hx$ to $Hgx$ in $H\backslash A$. Normalization makes this independent
of the representative $x$.

In `preserves_subgroup` the Haar modulus of conjugation by $g$, raised to
the $n$-th power, is the modulus of conjugation by $g^n$. The latter is one
by left and right invariance of $dh$. Positivity forces the original modulus
to be one as well. Thus the substitution $h\mapsto ghg^{-1}$ in
`average_translate` gives

$$
\int_H f(hgx)\,dh=\int_H f(ghx)\,dh.
$$

The pushforward of $\nu$ by `translate` is regular because the map is a
homeomorphism, and right invariant because the map commutes with every right
translation. For a continuous compactly supported $f$, the equality of
averages transfers integrability and the quotient integration formula from
$x\mapsto f(gx)$ to $f$, using left invariance of $dg$. Hence the pushforward
is compatible with the same two Haar measures. `IsCompatible.unique` gives
`preserves_quotient`.

Consequently, if $D(Hgx)=cD(Hx)$ for a complex scalar $c\ne1$, then

$$
I=\int_{H\backslash A} D(q)\,d\nu(q)
 =\int_{H\backslash A} D(\operatorname{translate}_g(q))\,d\nu(q)=cI,
$$

so $I=0$. In `integral_eq_zero` both change of variables by a measurable
equivalence and extraction of a constant factor hold with the Bochner
integral’s zero convention for nonintegrable functions.

## Application to the perturbation sum

Take $A=G(F)$, $g=i(z)$ and $H=$ `X.stabilizer C`, the image of the rational
points of the algebraic identity component of the twisted Levi centralizer.
In `centralizer_action`, `schemeCentralizer` lifts $z$ to a rational point
of the full centralizer. Its rational identity subgroup is normal, and
`IdentityComponent.positivePowerPoint` places a positive power of the lift
in that subgroup. These two properties pass to the image under $i$. In
particular, the proof requires no elementwise commutation between $g$ and $H$.

For each torus parameter $t$, `conj_cen_mul` and `point_conj` show that $g$
fixes the perturbed point. For every Levi space $L$, `weight_mul` shows that
left translation by $g$ preserves the weight. If $\omega$ is trivial on $H$,
the translated density therefore acquires exactly the factor $\omega(g)$.
Otherwise `weightedOrbit` is identically zero by definition, so the same
transformation law holds. No continuity of $\omega$ is required.

Applying `integral_eq_zero` gives `density_integral` for each $t$ and $L$.
Multiplying by the discriminant and the Levi correction still gives zero,
so `Finset.sum_eq_zero` proves pointwise vanishing. Under the hypotheses on
$\chi_\alpha$, [`arthurApproach`](ArthurApproachProof.md) makes the neighbourhood
filter of $1$ within `offRootWalls` nontrivial. The sum tends to zero there
because it is identically zero. `Tendsto.limUnder_eq` identifies this limit
with `arthurWeightedJ`.
