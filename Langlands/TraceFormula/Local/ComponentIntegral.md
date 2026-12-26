# Integrating over rational components: the proof

`Langlands.TraceFormula.Local.componentIntegral` proves
[`ComponentIntegralStatement`](ComponentIntegralStatement.md). The module
first develops integration along the finite fibers of
\(H\backslash G\to Z\backslash G\) for closed subgroups \(H\le Z\) in the
namespace `Langlands.QuotientIntegration`, and then assembles the statement.
No commutation between \(Z\) and \(H\), and no normality of \(H\) in \(Z\), is
used anywhere. All left quotients carry their Borel σ-algebras.

## Notation

Let \(G\) be a locally compact Hausdorff second countable group with a
measure \(dg\) finite on compact sets (a Haar measure in the statement), and
\(H\le Z\) closed subgroups with right invariant Haar
measures \(dh\), \(dz\). Let \(\nu_H\), \(\nu_Z\) be quotient measures
compatible with \((dg,dh)\) and \((dg,dz)\) (`IsCompatible`), let \(dh_Z\)
be a right invariant Haar measure on \(H\) viewed inside \(Z\) (the subgroup
`H.subgroupOf Z`) that the identification with \(H\) carries to \(dh\), and
suppose counting measure on \(H\backslash Z\) is compatible with
\((dz,dh_Z)\). For \(x\in G\) the map `relativeLeftQuotientMap H Z x`

\[
r_x : H\backslash Z\to H\backslash G,\qquad Ha\mapsto Hax,
\]

parametrizes the fiber of the projection above \(Zx\).

## The fiber sum

`fiberSum H Z φ` is the function

\[
(S\varphi)(Zx)=\sum_{q\in H\backslash Z}\varphi(r_x(q))
\]

on \(Z\backslash G\), written with `tsum`. It is well defined:
`relativeLeftQuotientMap_mul_left` shows \(r_{zx}(q)=r_x(qz)\) for
\(z\in Z\), and right multiplication by \(z\) is a bijection of
\(H\backslash Z\) (`rightTranslate`), so the sum is unchanged
(`tsum_relativeLeftQuotientMap_mul_left`). The value at the class of \(x\)
is the defining sum by `rfl` (`fiberSum_mk`). For a fixed class
\(q=Ha\) the map \(x\mapsto r_x(q)=Hax\) is continuous, so
\(x\mapsto\varphi(r_x(q))\) is measurable for measurable \(\varphi\)
(`measurable_comp_relativeLeftQuotientMap`). When \(H\backslash Z\) is
finite the sum is a finite sum, so \(S\varphi\) composed with the projection
\(G\to Z\backslash G\) is measurable, and `measurable_descend` gives
measurability of \(S\varphi\) itself (`measurable_fiberSum`).

## Nonnegative functions

`IsCompatible.lintegral_eq_lintegral_fiberSum` proves

\[
\int_{H\backslash G} f\,d\nu_H=\int_{Z\backslash G} Sf\,d\nu_Z
\]

for measurable \(f\colon H\backslash G\to[0,\infty]\). Take a continuous
normalizing function \(\rho\) for \(H\), so
\(\int_H\rho(hg)\,dh=1\) for all \(g\)
(`exists_continuous_isNormalizingFunction`). Then
`IsCompatible.lintegral_descend_eq` and Weil's formula on \(Z\)
(`IsCompatible.lintegral_eq_lintegral_quotientAverageENNReal`) give

\[
\int f\,d\nu_H=\int_G f(Hg)\rho(g)\,dg
 =\int_{Z\backslash G}\int_Z f(Hzg)\rho(zg)\,dz\,d\nu_Z(Zg).
\]

Fix \(g\). Since \(dh_Z\) is carried to \(dh\), the function
\(z\mapsto\rho(zg)\) on \(Z\) is a normalizing function for \(H\) inside
\(Z\) with respect to \(dh_Z\), and \(z\mapsto f(Hzg)\) is left invariant
under \(H\). The compatibility of counting measure and
`IsCompatible.lintegral_descend_eq` on \(Z\) give

\[
\int_Z f(Hzg)\rho(zg)\,dz=\int_{H\backslash Z} f(r_g(q))\,d\,\mathrm{count}(q)
 =\sum_{q} f(r_g(q))=(Sf)(Zg)
\]

by `lintegral_count'`. This is the computation of
`nestedQuotientFiberBound` carried out with equalities throughout; that
theorem ends with an inequality.

## The quotient measure as a finite sum

Suppose \(H\backslash Z\) is finite and let \(\rho_Z\) be any normalizing
function for \(Z\), with \(\mu=\rho_Z\,dg\). Then
\(\nu_Z\) is the image of \(\mu\) in \(Z\backslash G\)
(`IsCompatible.eq_map_withDensity`), and
`IsCompatible.eq_sum_map_relativeLeftQuotientMap` proves

\[
\nu_H=\sum_{q\in H\backslash Z}(x\mapsto r_x(q))_*\mu .
\]

Indeed for measurable \(f\ge0\) the previous identity gives

\[
\int f\,d\nu_H=\int_G (Sf)(Zx)\,d\mu(x)
 =\sum_q\int_G f(r_x(q))\,d\mu(x)
 =\sum_q\int f\,d\big((x\mapsto r_x(q))_*\mu\big),
\]

and a measure is determined by these integrals (`Measure.ext_of_lintegral`).
A single summand need not be related to \(\nu_H\) when \(H\) is not normal in
\(Z\); only the whole sum is.

## Integrable complex functions

`IsCompatible.integrable_fiberSum_and_integral_eq` proves that for a
measurable \(\nu_H\)-integrable \(\varphi\colon H\backslash G\to\mathbb C\)
the fiber sum \(S\varphi\) is \(\nu_Z\)-integrable and
\(\int\varphi\,d\nu_H=\int S\varphi\,d\nu_Z\). By the finite sum
decomposition, \(\varphi\) is integrable for each summand
(`integrable_finsetSum_measure`), so each
\(x\mapsto\varphi(r_x(q))\) is \(\mu\)-integrable (`integrable_map_measure`).
Their finite sum is \(S\varphi\) composed with the projection, hence
\(S\varphi\) is integrable for the image measure \(\nu_Z\), and

\[
\int S\varphi\,d\nu_Z=\int_G\sum_q\varphi(r_x(q))\,d\mu(x)
 =\sum_q\int\varphi\,d\big((x\mapsto r_x(q))_*\mu\big)=\int\varphi\,d\nu_H
\]

by `integral_map`, `integral_finsetSum` and `integral_finsetSum_measure`.
This replaces the decomposition into four nonnegative parts suggested on the
statement page.

## Assembling the statement

Put \(Z=Z_G(p)\) and \(k=\#(H\backslash Z)\). A `Components` witness makes
\(H\backslash Z\) finite and supplies \(dh_Z\), its transport to \(dh\) and the
counting compatibility; `OrbitMeasure` supplies closedness and the
compatibility of \(\nu_H\) and \(\nu_Z\).

*Finite fiber sum.* For measurable integrable \(\varphi\), take
\(\psi=S\varphi\). Measurability is `measurable_fiberSum`, integrability and
equality of integrals are the previous section, and the pointwise formula
holds by definition.

*Pushforward.* The total mass of counting measure on \(H\backslash Z\) is
\(k\), so `IsCompatible.map_leftQuotientProjection` gives
\(\pi_*\nu_H=k\,\nu_Z\) for \(\pi(Hx)=Zx\).

*Character, \(Z\le\ker\omega\).* Then `weightedOrbit` on \(H\backslash G\)
is the pullback by \(\pi\) of `weightedOrbit` on \(Z\backslash G\), which is
continuous because its composite with the quotient map,
\(x\mapsto\omega(x)f(x^{-1}px)\), is. Hence `integral_map`, the pushforward
and `integral_smul_measure` give \(O_H^\omega(f)=k\,O_Z^\omega(f)\). The
identity coset shows \(k>0\), so \(k^{-1}O_H^\omega(f)=O_Z^\omega(f)\); the
vanishing clause is vacuous.

*Character, \(Z\not\le\ker\omega\).* Here \(O_Z^\omega(f)=0\) by the zero
branch of `weightedOrbit`, and it suffices to show \(O_H^\omega(f)=0\). If
\(H\not\le\ker\omega\) this is again the zero branch. Otherwise
\(\varphi=\) `weightedOrbit B p h ω f` satisfies
\(\varphi(Hy)=\omega(y)f(y^{-1}py)\) and is continuous, hence measurable.
If \(\varphi\) is not \(\nu_H\)-integrable, its Bochner integral is zero by
convention (`integral_undef`). If it is integrable, the fiber sum clause
gives \(O_H^\omega(f)=\int\psi\,d\nu_Z\) with
\(\psi(Zx)=\sum_q\varphi(r_x(q))\). Choose \(z_0\in Z\) with
\(\omega(z_0)\ne1\). For \(a\in Z\), since \(a\) and \(z_0\) fix \(p\),

\[
\varphi(Haz_0x)=\omega(a)\omega(z_0)\omega(x)f(x^{-1}px)
 =\omega(z_0)\,\varphi(Hax),
\]

so the fiber sum at \(z_0x\) is \(\omega(z_0)\psi(Zx)\). By the invariance of
the fiber sum under left multiplication by \(Z\) it is also \(\psi(Zx)\).
Thus \((\omega(z_0)-1)\psi(Zx)=0\), so \(\psi=0\) and \(O_H^\omega(f)=0\).
Both sides of the index identity then vanish.

The integrals are total Bochner integrals throughout: no convergence of the
orbital integrals of a continuous test is asserted, and the sums over
\(H\backslash Z\) are finite.
