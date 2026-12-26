# Proof of the positive split centre comparison

`Langlands.Stabilization.TwistedElliptic.splitCentreStatement` proves
`SplitCentreStatement` from [SplitCentre](SplitCentre.md). Let $G$ be a
connected reductive group over a number field $F$ and $\theta$ an
$F$-automorphism of $G$. Write $V=\operatorname{Hom}(X_F^*(G),\mathbf R)$
(`RealCharacterDual F G`), $\log$ for `characterLog F G`, $f_*$ for
`realCharacterDualMap` along a homomorphism $f$ (precomposition with
restriction of characters), and $D=\theta_*-1$ (`splitDifference`). The
statement has five parts, proved separately below and assembled in
`splitCentreStatement`.

Throughout, $i:T\to G$ is a split component of the centre, obtained from
`Langlands.GroupScheme.exists_isSplitComponent`. By
`Langlands.GroupScheme.characterRestriction` the restriction
$X_F^*(G)\to X^*(T)$ is injective with image of finite index, so
$i_*:\operatorname{Hom}(X^*(T),\mathbf R)\to V$ is a linear isomorphism
(`realCharacterDualRestrictionEquiv`).

## Split components and the positive centre

`positiveCentre_eq_imageSubgroup` shows that `positiveCentre G` equals the
positive image `PositiveRealTorus.imageSubgroup F T G i` of any split
component $i$. The positive centre is the supremum of the images of all
central split tori $j$. Each such $j$ factors through $i$
(`IsSplitComponent.exists_comp_eq`), so its image lies in that of $i$
(`PositiveRealTorus.imageSubgroup_le_of_factor`), and $i$ itself is one of
the tori in the supremum. This is the first half of the fifth part.

`bijective_characterLog_imageSubgroup` shows that, for a split torus $T$ with
injective finite-index restriction, $\log$ is a bijection from the positive
image of $i$ onto $V$. After a splitting $T\cong\mathbf G_m^I$, the
logarithm of the image of a positive point $a$ is $i_*(\log a)$
(`PositiveRealTorus.characterLogHom_positivePointMap`), and the logarithm of
the intrinsic positive subgroup of $T$ is an isomorphism onto
$\operatorname{Hom}(X^*(T),\mathbf R)$, composed with the isomorphism $i_*$
(`PositiveRealTorus.positiveAmbientLogEquiv`). This gives injectivity;
surjectivity comes from the section `PositiveRealTorus.logSection`.

`finiteDimensional_realCharacterDual` shows that $V$ is finite dimensional,
being isomorphic to $\operatorname{Hom}(X^*(T),\mathbf R)\cong\mathbf R^I$
(`PositiveRealTorus.dualCoordinatesEquiv`). `finiteDimensional_and_bijective`
combines these results into the first two parts.

## The twisted positive centre and the fixed space

`range_characterLog_positiveTwistedCentre` is the third part. The inclusion
of the range in $\ker D$ is `log_mem_fixedSpace`. Conversely, let
$v\in\ker D$, so $\theta_*v=v$, and let $x\in$ `positiveCentre G` with
$\log x=v$. Composing a central split torus with $\theta$ gives a central
split torus (`isCentralSplitTorus_comp_iso`), and adelic points are
functorial (`AdelicGroupPoints.map_comp_apply_of_hom`, `map_mem_imageSubgroup`). Hence
$\theta$ maps `positiveCentre G` into itself (`map_mem_positiveCentre`). Since
$\log\theta(x)=\theta_*\log x=v=\log x$ (`characterLog_map`) and $\log$ is
injective on the positive centre, $\theta(x)=x$. So $x$ lies in
`positiveTwistedCentre θ`.

## Existence of a twisted split component

The twisted centre `twistedCenter θ` is the intersection of the centre with
the fixed points of $\theta$. `twistedCenter_isClosedRepresentable`
represents it by a closed subgroup: the intersection
(`subgroupIntersection`) of the closed representative
`Centralizer.ambientCenter` of the centre with a closed representative of
`endomorphismFixedSubgroup θ.hom`.

`exists_twistedCentre_torus` takes a split component $a_0:A\to H$ of this
closed representative $h:H\to G$. Then $a=h\circ a_0$ is a split subtorus of
$G$ whose image lies in the twisted centre. A homomorphism $\varphi$ from a
split torus with image in the twisted centre lifts through $h$
(`IsRepresentedBy.liftOfLE`). The lift is central in $H$ because the image
of $h$ consists of central points (`isCentral_of_range_le_center`). Hence the
lift factors through $a_0$
(`IsSplitComponent.exists_comp_eq_of_isCentral`), and so $\varphi$ factors
through $a$. `exists_isTwistedSplitComponent` deduces the fourth part: the
image of every split subtorus in the twisted centre lies in that of $a$.

The same factorization holds for an arbitrary twisted split component $a$
(`IsTwistedSplitComponent.exists_comp_eq`). Factor first through the
subtorus above. Its image lies in that of $a$ by maximality, and $a$
represents its own image, so the map lifts through $a$. Moreover, a twisted
split component is a central split torus
(`IsTwistedSplitComponent.isCentralSplitTorus`) fixed by $\theta$
(`IsTwistedSplitComponent.comp_hom_eq`). Hence its positive image lies in
`positiveTwistedCentre θ` (`IsTwistedSplitComponent.imageSubgroup_le`).

## The fixed space comes from the twisted split component

`fixedSpace_le_range` shows that $\ker D$ is contained in the range of $a_*$
for every twisted split component $a:A\to G$. Let $v\in\ker D$. Since
$\theta\circ i$ is again a central split torus, it factors through $i$:
$\theta\circ i=i\circ\varphi$ for an endomorphism $\varphi$ of $T$. Put $w=i_*^{-1}v$.
Then $i_*\varphi_*w=(i\circ\varphi)_*w=\theta_*i_*w=\theta_*v=v=i_*w$, so
$\varphi_*w=w$.

Choose a splitting $e:T\cong\mathbf G_m^I$. For $n\in\mathbf Z^I$, let
$\nu_n:\mathbf G_m\to T$ be the cocharacter corresponding to $n$
(`splitTorus.cocharacterLatticeEquiv`, transported by $e$). Let
$\kappa_n=(\nu_n)_*(\mathrm{ex})$, where $\mathrm{ex}$ (`gmExponent`) sends
an endomorphism of $\mathbf G_m$ to its exponent (`gmEndEquiv`). In the
coordinates `PositiveRealTorus.dualCoordinatesEquiv`, $\kappa_n$ has
coordinates $n$. The endomorphism $\varphi$ acts on cocharacters by a
$\mathbf Z$-linear map $\psi$ with $\nu_{\psi(n)}=\varphi\circ\nu_n$, so
$\varphi_*\kappa_n=\kappa_{\psi(n)}$.

The lemma `mem_span_fixed_of_integral` now shows that $w$ is a real linear
combination of the $\kappa_n$ with $\psi(n)=n$. Its input is an operator on
a real vector space that preserves an integral structure; it concludes that
every fixed vector lies in the real span of the fixed integral vectors. The
proof identifies $V$ with $\mathbf R\otimes_{\mathbf Z}\mathbf Z^I$
(`TensorProduct.piScalarRight`). Since $\mathbf R$ is flat over
$\mathbf Z$, the kernel of $1\otimes(\psi-1)$ is $\mathbf R$ tensored with
$\ker(\psi-1)$ (`Module.Flat.ker_lTensor_eq`).

For a fixed $n$ the cocharacter $i\circ\nu_n$ of $G$ is central, and it is
fixed by $\theta$ because $\theta\circ i\circ\nu_n=i\circ\varphi\circ\nu_n
=i\circ\nu_n$. Its image therefore lies in the twisted centre, so it
factors as $a\circ g$ for some $g:\mathbf G_m\to A$. This gives
$i_*\kappa_n=(i\circ\nu_n)_*\mathrm{ex}=a_*(g_*\mathrm{ex})$. Thus
$v=i_*w$ lies in the range of $a_*$. Composites of the maps $f_*$ are
computed by `Langlands.Global.AdelicGroupPoints.realCharacterDualMap_comp_apply`.

`positiveTwistedCentre_eq_imageSubgroup` is the second half of the fifth
part. The inclusion of the image in the twisted centre is
`IsTwistedSplitComponent.imageSubgroup_le`. Conversely, let $x$ lie in the
twisted positive centre. Then $\log x\in\ker D$, so $\log x=a_*u$ for some
$u$. The positive logarithm of the split torus $A$ is an isomorphism
(`PositiveRealTorus.positiveLogEquiv`), so there is a positive point $b$ of
$A$ with $\log b=u$. Its image $y=a(b)$ lies in the positive image of $a$,
hence in `positiveCentre G`, and $\log y=a_*u=\log x$. Since $\log$ is
injective on the positive centre, $x=y$.
