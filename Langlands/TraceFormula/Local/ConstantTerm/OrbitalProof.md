# Normalized orbital identity on a twisted Levi chart

`constantTermOrbital` proves `ConstantTermOrbitalStatement` from
[Basic](Basic.md). Write $I_M$ and $I_G$ for `SimultaneousTransfer.orbital`
on the Levi and ambient spaces, before discriminant normalization. For the
matched subgroups $A$ and $H$, the assertion is

$$
 d_M I_M(p,\omega\circ i,f_{M,\omega}) = d_G I_G(j(p),\omega,f),
 \qquad d_G=d_M\sqrt{\delta_P(p)}\,a.
$$

The hypothesis on $d_G,d_M$ supplies the discriminant comparison. The
Jacobian hypothesis supplies the change of variables at every conjugate of
$p$. The proof adapts [parabolic descent for Schwartz–Bruhat tests](../../../Endoscopy/SimultaneousTransfer/ParabolicOrbit.md)
to continuous tests. It uses positivity and conjugation invariance of the
modulus without requiring local constancy.
The assumed integrability of the ambient weighted orbit is enough for
Fubini's theorem, so the proof does not use compact support separately.

## Character and quotient measures

Since $e:A\simeq H$ is onto and $e(x)=i(x)$ in $G$, the restrictions of
$\omega\circ i$ to $A$ and of $\omega$ to $H$ are trivial simultaneously.
If $\omega$ is nontrivial on $H$, `weightedOrbit` is the zero function on
both quotients and both integrals vanish.

Suppose $H\leq\ker\omega$. Let $F$ be the ambient weighted orbit and let
$\nu_A,\nu_H$ be the given compatible quotient measures. By `iwasawaMeasure`,
`radicalMeasure dg dm` is a product $du\,dk$ of Haar measures for which
$dg$ is the image of $dm\,du\,dk$ under $(m,u,k)\mapsto i(m)uk$.
Because $e$ preserves the subgroup Haar measures,
`quotientMeasure_eq_smul_map_product` with scalar one gives

$$
 q(Am,u,k)=H i(m)uk,\qquad
 \nu_H=q_*(\nu_A\times du\times dk).
$$

The map $q$ is continuous. The hypothesis on $F$ therefore gives
integrability of $F\circ q$ for the product measure. The ambient orbital
integral equals the integral over $A\backslash M$ of
$\int_{U\times K} F(q(Am,u,k))\,du\,dk$ by `integral_map` and `integral_prod`.

## The inner integral

Fix a representative $m$ and put $y=m^{-1}pm$. The lemmas `LeviChart.conj_i`
and `LeviChart.conj_U` give `LeviChart.conj_iuk`, namely

$$
 (i(m)uk)^{-1}j(p)(i(m)uk)=k^{-1}j(y)c_y(u)k,\qquad
 c_y(u)=\operatorname{Ad}(j(y))^{-1}(u^{-1})u.
$$

Since $\omega$ kills $U$, the integrand is $\omega(i(m))g(c_y(u),k)$,
where $g(v,k)=\omega(k)f(k^{-1}j(y)vk)$. Continuity of the twisted actions,
$f$ and $\omega$ gives continuity of $g$. The map $c_y$ is measurable,
and `LeviChart.Jacobian` gives $(c_y)_*du=a^{-1}du$. Applying
`Measure.map_prod_map` to $c_y\times\mathrm{id}_K$ and then
`integral_smul_measure` gives the inner integral as

$$
 \omega(i(m))a^{-1}\int_{U\times K} g(v,k)\,dv\,dk.
$$

By `LeviChart.modulus_conj`, $\delta_P(y)=\delta_P(p)$. Thus the displayed
quantity is the Levi weighted orbit of $f_{M,\omega}$ at $Am$ divided by
$a\sqrt{\delta_P(p)}$. Both factors are positive by the Jacobian hypothesis
and `mulEquivHaarChar_pos`. Pulling the reciprocal out of the quotient
integral and substituting the given value of $d_G$ proves the identity.

## Source conventions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
§I.3.1, printed pp. 56–57 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
give the Iwasawa measure and the orbital comparison with a common
centralizer measure. Their displayed test on p. 56 contains conjugation by
$uk$ and the inverse character. As explained in [Basic](Basic.md),
`LeviChart.constantTerm` uses Waldspurger, *La formule des traces locale
tordue*, §5.4, p. 125 (`waldspurger-2012-formule-traces-locale-tordue`,
SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
It integrates $\omega(k)f(k^{-1}j(y)uk)$ and multiplies by
$\sqrt{\delta_P(y)}$.
