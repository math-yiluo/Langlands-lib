# The modulus on a twisted Levi space

`Langlands.TraceFormula.Local.ConstantTerm.modulusStatement` proves
`ModulusStatement` from [Basic](Basic.md). For every twisted Levi chart `P`
under the stated hypotheses, the function $y\mapsto\delta_P(y)$ is continuous
as a real-valued function on the locally compact space $Y$, and
$\delta_P(m^{-1}ym)=\delta_P(y)$ for every $m\in M$ and $y\in Y$.

The local constant term in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, §I.3.1, pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`), provides the setting.
The factor $\delta_P(y)^{1/2}$ comes from the formula in Waldspurger,
*La formule des traces locale tordue*, §5.4, p. 125
(`waldspurger-2012-formule-traces-locale-tordue`). The two properties here
follow from the chart axioms and the Haar character on the radical $U$.

## How the action on the radical varies

Write $A_y$ for `P.adU y`, the restriction of $\operatorname{ad}(j(y))$ to
$U$. Write $D_m$ for `P.AdU m`, conjugation by $i(m)$ on $U$. The chart's
`normal` property at $m$ and $m^{-1}$ ensures that conjugation and its inverse
preserve $U$. Both maps are continuous by the topological group laws.

The relation $\delta x=\operatorname{ad}(\delta)(x)\delta$ gives `left_ad`.
The pointwise version of `TwistedSpace.ad_left` gives
$\operatorname{ad}(x\delta)=\operatorname{Int}(x)\circ\operatorname{ad}(\delta)$.
Applying this identity to $\operatorname{ad}(\delta)(x)\delta$ and using
multiplicativity gives `ad_right`, namely
$\operatorname{ad}(\delta x)=\operatorname{ad}(\delta)\circ\operatorname{Int}(x)$.
Since $j$ respects both actions, restriction to $U$ yields `adU_left` and `adU_conj`,

$$
A_{my}=D_m\circ A_y,\qquad A_{m^{-1}ym}=D_m^{-1}\circ A_y\circ D_m.
$$

## Invariance and continuity

Write $\chi$ for `MeasureTheory.mulEquivHaarChar`. By definition,
$\delta_P(y)=\chi(A_y)$. In `modulus_conj`, applying $\chi$ to the second
identity and using `mulEquivHaarChar_trans` and `mulEquivHaarChar_symm` gives

$$
\delta_P(m^{-1}ym)=\chi(D_m)\,\chi(A_y)\,\chi(D_m)^{-1}=\chi(A_y).
$$

The factors commute in the nonnegative reals and `mulEquivHaarChar_pos`
justifies cancellation.

In `continuous_modulus`, choose $y_0$ using nonemptiness of the twisted space.
Let $e$ be the inverse of the homeomorphism $m\mapsto my_0$ from $M$ to $Y$
(`TwistedSpace.chartHomeomorph`). The first identity factors the whole family
as $A_y=D_{e(y)}\circ A_{y_0}$. With $a(y)=i(e(y))$, this gives

$$
 A_y(u)=a(y)A_{y_0}(u)a(y)^{-1},\qquad
 A_y^{-1}(u)=A_{y_0}^{-1}\big(a(y)^{-1}u\,a(y)\big).
$$

Both expressions are jointly continuous in $(y,u)$ by continuity of $a$,
the group operations and the fixed automorphism $A_{y_0}$ and its inverse.
The closed subgroup $U$ is locally compact and Hausdorff with its induced
Borel structure. Applying `Langlands.Haar.automorphismHaarModulusContinuity`
to `P.adU` and the regular Haar measure `haar` on $U$ gives the required
continuity of $y\mapsto\chi(A_y)$ in $\mathbb R$.
