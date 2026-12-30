# One normalized constant term on the full orbital quotients

`rationalDescent` proves [RationalDescentStatement](RationalDescent.md) over a
nonarchimedean local field of characteristic zero. Fix the ambient and Levi
[orbital data](../../../Endoscopy/SimultaneousTransfer/Source.md) `D` and `R`.
For each compatible choice of parabolic coordinates the proof realizes those
coordinates by a `LeviChart`. All such choices with the same inclusions
induce a single complex-linear map on orbital classes. The key point is that
common strongly regular evaluations separate the **full** Levi quotient.

## Recovering the chart

Start with a `ParabolicChart` satisfying the Iwasawa integration identity.
Write $a_y$ for the given automorphism of $U$ induced by
$\operatorname{Ad}(j(y))$. Surjectivity of $a_y$ and injectivity of the
ambient automorphism show that $\operatorname{Ad}(j(y))g$ lies in $U$ exactly
when $g$ does. By `TwistedSpace.ad_left`, changing $y$ to $my$ postcomposes
the ambient automorphism with conjugation by $i(m)$. Hence $i(M)$ normalizes
$U$.

Fix $y$ in the twisted Levi space. In `embedding_of_parabolic` the change
of variables $(m,u)\mapsto(my,a_y^{-1}(u))$ is a homeomorphism. The given
twisted product embedding takes its value to

$$
 j(my)\,a_y^{-1}(u)=i(m)u\,j(y).
$$

Applying the inverse of the left orbit chart at $j(y)$ therefore gives a
closed embedding $(m,u)\mapsto i(m)u$. Its closed image times the compact
subgroup $K$ is closed. The preimage of the open complement under
$(m,u,k)\mapsto i(m)uk$ is empty. The Iwasawa pushforward identity gives
this complement Haar measure zero, so positivity on nonempty open sets
forces $G=i(M)UK$. `LeviChart.ofParabolic` uses the resulting factorization
and retains both inclusions, $U$ and $K$.

The induced action on $U$ agrees with $a_y$ by the restriction identity.
The pushforward of $du$ by $a_y$ is both $\delta(y)^{-1}du$, by
`mulEquivHaarChar_smul_map` for the Haar modulus $\delta$, and
$(r(y)^2)^{-1}du$ for the chart root $r$. `ParabolicChart.scale_unique`
gives $\delta(y)=r(y)^2$. Thus the modulus is locally constant, and its
positive square root recovers $r$. With the original $du$ and $dk$,
`ofParabolic_eq` recovers the entire parabolic chart. Associativity gives
`ofParabolic_measure` for the same product measure. For rational coordinates,
`realizes_of_iwasawa` uses `leviJacobian` to identify $r(y)^2$ with the
absolute determinant on the radical Lie algebra.

For **any** realization, `Realizes.constant` rewrites by its parabolic chart
equality and invokes `constantTermParabolic`. This identifies the prescribed
test integral with the [normalized constant term](Basic.md) using the
measure deduced from $dg$ and $dm$,

$$
 g(y)=\delta(y)^{1/2}\int_{U\times K}\omega(k) f(k^{-1}j(y)uk)\,du\,dk.
$$

## Descent and independence

`Source.convergence` applies `semisimpleOrbitProper` and `weightedIntegrable`
separately to `D` and `R`. Properness on the neutral centralizer quotient
bounds the support of the continuous weighted orbit function by the compact
inverse image of the test support. When the character is nontrivial on the
integrating subgroup the function is zero by definition.

For the initial coordinates `L`, apply
[`SourceRestriction.descent`](../../../Endoscopy/SimultaneousTransfer/SourceRestriction.md).
`parabolicTest` gives the linear map on Schwartz–Bruhat functions.
At a common regular point $p$, write $A_p$ for the radical differential.
`leviJacobian` supplies the commutator Jacobian $|\det(1-A_p^{-1})|_F$.
`leviDiscriminant` identifies the ambient square root of the discriminant
with the Levi square root times $r(p)|\det(1-A_p^{-1})|_F$. With the
matched neutral measures and restricted character, `parabolicOrbit` then
gives equality of the two normalized evaluations. By `leviSeparation`,
a test in the ambient common kernel maps into the kernel for all strongly
regular Levi points. The quotient lift $T$ satisfies

$$
 \operatorname{ev}^{M}_p(Tx)=\operatorname{ev}^{G}_{j(p)}(x).
$$

For another compatible `L'`, equality of the twisted inclusions alone
identifies its common regular points with those for `L` and identifies the
ambient evaluation points. Hence the same equation holds for $T$ with `L'`.
Given a test $f$, take $g$ to be `L'.chart.constantTest` applied to $f$ with
the ambient character. `Realizes.constant` gives the displayed test formula
for each realization of `L'`. `SourceRestriction.evaluation` gives precisely
the evaluations of $T[f]$ on $[g]$. Applying `SourceRestriction.eq_of_eval`
with `leviSeparation` yields $T[f]=[g]$. The same argument for `L` proves
uniqueness on every input class. No equality of representatives for different
choices is needed.

## Conventions

The orbital quotients, matched neutral measures and constancy of the map
under changes of parabolic and compact subgroup follow Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 p. 34 and
I.3.1 pp. 56–57 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
Here `Source.tests` uses the semisimple strongly regular locus and fixed
Haar choices. Compatibility includes the Iwasawa identity. The test formula
uses Waldspurger, *La formule des traces locale tordue*, §5.4 p. 125
(`waldspurger-2012-formule-traces-locale-tordue`, PDF SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
[Basic](Basic.md) explains the difference from the integral printed on p. 56
of the volume.
