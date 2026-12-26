# Pullback of parabolic spectra by an automorphism: proof

`Langlands.TraceFormula.TwistedDiscrete.parabolicSpectrumPullback` proves
[`ParabolicSpectrumPullbackStatement`](ParabolicSpectrumPullbackStatement.md) with
the hypotheses stated there. It is the theorem
`SpectrumPullback.parabolicSpectrumPullback_of_relativePacketPullback`, which derives the
statement from [`RelativePacketPullbackStatement`](RelativePacketPullbackStatement.md),
applied to `relativePacketPullback` from the module
[`RelativePacketPullbackProof`](RelativePacketPullbackProof.md). The regularity clause
is proved directly. The packet and spectrum equivalences come from two applications of
the relative-packet transport at zero shift: once to $(\tau,e,\chi)$ and once to the
inverse data $(\tau^{-1},e^{-1},\psi)$. The covariance of the right actions is a
direct computation on the canonical quotient.

## Notation

Here $X$ and $Y$ are inducing parabolics with groups $P=$ `X.P` and $Q=$ `Y.P` in $G$,
$\tau\colon G\cong G$, $e\colon Q\cong P$ and $m\colon N\cong M$ satisfy
$e\,p_X=p_Y\,\tau^{-1}$ and $l_Y\,e=m\,l_X$ (composition in diagram order, as Lean's
`≫`). Write $a=\tau^{-1}$ on $G(\mathbb A)$
(`AdelicGroupPoints.map F G G τ.inv`) and
$$
(\Pi_{\tau,\chi}\Theta)(g)=\chi(ag)\,\Theta(ag)
$$
for `packetPullback τ χ`. Let $U_{\tau,\chi}$ be
`(quotientCharacterMultiplier … χ …).trans (canonicalL2Iso τ.symm)`, the unitary of the
statement, and $\rho$ be `canonicalL2RightAction`. The Borel structure on the canonical
quotient $[G]$ is `canonicalQuotient_borelSpace`. Since it is a proposition, the choice of
reductivity witness ($D$ or $D'$) does not matter.

## Regularity cones (`regular_cone`)

Let $r_2=$ `Y.r.compAmbientIso τ.symm`. This is the root presentation of $Y$ moved
along $\tau^{-1}$, a presentation for $p_Y\tau^{-1}\colon Q\to G$. Its torus embedding is
still a monomorphism, because it is that of `Y.r` composed with the isomorphism
underlying $\tau^{-1}$. Its relative Weyl group is finite by `D.hG`. The hypotheses
on $e$ and $m$ give equalities of subgroup functors, using
`SubgroupFunctor.range_iso_comp`:
$$
\operatorname{range}(p_X)=\operatorname{range}(p_Y\tau^{-1}),\qquad
\operatorname{range}(l_Xp_X)=\operatorname{range}(l_Yp_Y\tau^{-1}).
$$
So `X.r` and $r_2$ present the same parabolic and Levi of $G$ in two ways, related by
$e$ with $e\,p_X=p_Y\tau^{-1}$.
`rootPresentationRegularityComparison` then gives, for every $R$, an $S$ such that
$r_2$-regularity of level $S$ at $e^*\lambda$ implies `X.r`-regularity of level $R$ at
$\lambda$, for every complex parameter $\lambda$ of $P$.

Now let $\nu$ be a real character parameter of $Q$ and suppose `Y.r` is regular of level
$S$ at $e^*\lambda+i\nu$. By `EisensteinLine.isRegularParameter_add_imaginaryParameter`,
adding the imaginary parameter does not change regularity, so `Y.r` is regular of level
$S$ at $e^*\lambda$. By `eisensteinRegularityAmbientTransport` for $\tau^{-1}$, regularity
of `Y.r.compAmbientIso τ.symm` is equivalent to regularity of `Y.r`. So $r_2$ is
regular at $e^*\lambda$, and `X.r` is regular of level $R$ at $\lambda$. The level $S$
depends only on $R$, which gives the first clause uniformly in $\nu$. The same lemma
applied to the inverse data $(Y,X,\tau^{-1},e^{-1},m^{-1})$ gives the cone hypothesis
of the second application below.

## The inverse data

Put $\psi(g)=\chi(ag)^{-1}$, that is `(χ.comp a.toMonoidHom)⁻¹`. It is continuous. It
is trivial on `canonicalRationalSubgroup F G`, because $a$ preserves that subgroup
(`RestrictionSplitCentre.map_mem_canonicalRationalSubgroup τ.symm`) and $\chi$ is
trivial there. Moreover, by `map_inv_map` ($a\circ\tau=\mathrm{id}$ on $G(\mathbb A)$),
$$
\psi(\tau g)\,\chi(g)=1\qquad(g\in G(\mathbb A)).
$$
Formal manipulation of isomorphisms turns the hypotheses on $(e,m,u)$ into
$e^{-1}p_Y=p_X\tau$, $l_Xe^{-1}=m^{-1}l_Y$ and $\iota_{U_X}e^{-1}=u^{-1}\iota_{U_Y}$.
Applying the compact hypothesis at $\tau g$ and using `map_inv_map` gives
$\tau g\in K_{D'}\iff g\in K_D$.

## Two applications of the relative-packet transport

At zero shift `shiftedSection` is `packetPullback` itself (`shiftedSection_zero`: the
height factor is $\exp 0=1$). So the inducing-form hypothesis of
`RelativePacketPullbackStatement` is supplied by
[`inducingFormPullback`](InducingFormPullbackProof.md), and the cone hypothesis by
`regular_cone`, both for the original and for the inverse data. The first application
gives

* packets of $X$ are sent by $\Pi_{\tau,\chi}$ to packets of $Y$;
* $f\in$ `parabolicSpectrum` of $X$ implies $U_{\tau,\chi}f\in$ `parabolicSpectrum` of $Y$.

The second gives the same with $X,Y$ exchanged and $(\tau,\chi)$ replaced by
$(\tau^{-1},\psi)$.

**Packets.** `packetPullback_symm_packetPullback`:
$$
(\Pi_{\tau^{-1},\psi}\Pi_{\tau,\chi}\Theta)(g)=\psi(\tau g)\,\chi(g)\,\Theta(g)=\Theta(g).
$$
So if $\Pi_{\tau,\chi}\Theta$ is a packet of $Y$, then $\Theta$ is a packet of $X$.

**Spectra.** `twisted_inverse` shows that $U_{\tau^{-1},\psi}U_{\tau,\chi}=c\cdot\mathrm{id}$
for a nonzero constant $c$. Here `canonicalL2Iso` is almost everywhere composition with
the induced quotient map, times the normalization scalar of the pushforward measure
(`coeFn_canonicalL2Iso`). That normalization is nonzero
(`NormalizedL2Pullback.normalization_ne_zero`). The two quotient maps compose to the
identity of $[G]$, and the two multiplier weights multiply to $\psi(\tau g)\chi(g)=1$.
So $c$ is the product of the two normalization scalars. If
$U_{\tau,\chi}f$ lies in the spectrum of $Y$, the second application puts $c f$ in the
spectrum of $X$. The spectrum is a submodule, so $f=c^{-1}(cf)$ lies in it too.

## Covariance (`twisted_covariance`)

`canonicalL2RightAction` agrees with `quotientRightRegular` on the canonical quotient
(`canonicalL2RightAction_eq_quotientRightRegular`). Both are almost everywhere right
translation, and the two right translations of $[G]$ coincide
(`rightTranslate_eq`). `canonicalL2Iso_rightAction` for $\tau^{-1}$ moves $\rho(g)$ past
`canonicalL2Iso τ.symm` as $\rho(ag)$. `quotientCharacterMultiplier_covariance` then
moves $\rho(ag)$ past the multiplier by $\chi$ and produces the factor $\chi(ag)$:
$$
\rho(g)\,U_{\tau,\chi}f=\chi(ag)\,U_{\tau,\chi}\,\rho(ag)f .
$$
