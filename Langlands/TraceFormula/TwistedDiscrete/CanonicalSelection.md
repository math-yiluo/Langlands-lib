# The selection by infinitesimal and spherical characters on the canonical $L^2$

This module specializes the selection of
`Langlands.TraceFormula.TwistedDiscrete.Selection` to the right regular
representation on $L^2([G])$, $[G]=A_G\,G(F)\backslash G(\mathbb A_F)$, with the
archimedean points $G(F_\infty)$ as Lie group. It also checks the twist theorem
`twistImage_mem_selectedParts` against three kinds of twists: the twists
$I_\theta$ of the canonical $L^2$, the ordinary case $\theta=\mathrm{id}$, and the
inner twists $\rho(\gamma)$.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, printed pp. 1205–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`).
There $\pi_{\mathrm{disc},\nu}(c^V)$ is built from the discrete part of the space
of automorphic forms that transform under $A_G$ by the character $\chi_G$ (the
unique character of $A_G$ with $\theta(\chi_G)=\chi_G\,\omega$ that is trivial on
$A_{\tilde G}$) and are square integrable modulo $A_G$ (printed p. 1204). For
$\omega=1$ this character is trivial and the space is $L^2([G])$. The conditions
are an infinitesimal character $\nu$ of $G(F_\infty)$, vectors invariant under
$K^V$ and a character $c^V$ of the spherical Hecke algebras outside $V$. The source
assumes that $c^V$ is $\omega,\hat\theta$-invariant and that
$\theta(\nu)=\nu+d\omega$. This module treats the case $\omega=1$. As in `Selection`, the scalar
$|\det(1-\theta)_{|\mathcal A_G/\mathcal A_{\tilde G}}|^{-1}$, the twist by a
character $\lambda$ and the Fourier coefficient at $X=0$ are not part of the
selection and do not appear here.

## General twists

These results hold for any norm-preserving representation $\rho$ of a group $G$
on a complex inner product space $H$, a Lie group $L$ and a homomorphism
$\iota:L\to G$, with the notation of `Selection`.

- `twistCovariant_refl_iff`: $U$ is a twist for $\theta=\mathrm{id}$ with trivial
  character (`TwistCovariant ρ (MulEquiv.refl G) 1 U`) exactly when $U$ commutes
  with every $\rho(g)$.
- `twistImage_mem_selectedParts_of_commute`: **the ordinary case.** If a linear
  isometric equivalence $U$ commutes with $\rho$, then $U(E)$ is a selected
  isotypic part whenever $E$ is. The proof applies
  `twistImage_mem_selectedParts` with $\theta=\mathrm{id}$, $\chi=1$,
  $\theta_L=\mathrm{id}$ and $\varphi=\mathrm{id}$; every hypothesis then holds,
  the one on generators by `inverseDifferential_refl`.
- `twistImage_refl`: the identity fixes every closed subspace, so for
  $\theta=\mathrm{id}$ and $U=\mathrm{id}$ the twist acts trivially on isotypic
  parts.
- `representationIsometry ρ hρ γ` is $\rho(\gamma)$ as a linear isometric
  equivalence of $H$, with inverse $\rho(\gamma^{-1})$;
  `representationIsometry_apply` unfolds it.
- `twistCovariant_representationIsometry`: **inner twists.** $\rho(\gamma)$ is a
  twist for the inner automorphism $g\mapsto\gamma g\gamma^{-1}$
  (`MulAut.conj γ`) with trivial character, since
  $\rho(\gamma g\gamma^{-1})\rho(\gamma)=\rho(\gamma)\rho(g)$.
- `twistImage_representationIsometry`: $\rho(\gamma)$ maps every isotypic part
  onto itself, because isotypic parts are $\rho(G)$-invariant
  (`isotypicPart_invariant`).
- `twistImage_representationIsometry_mem_selectedParts`: let $K\le GV$ and let
  $\gamma$ commute with every element of $GV$ and of $\iota(L)$. Then
  $\theta=\mathrm{Ad}\,\gamma$ fixes $GV$ pointwise, hence preserves $K$ and
  $GV$ and leaves $c$ unchanged on $GV$, and $\theta\circ\iota=\iota$; with
  $\theta_L=\mathrm{id}$ and $\varphi=\mathrm{id}$, `twistImage_mem_selectedParts`
  shows that $\rho(\gamma)(E)$ is a selected isotypic part whenever $E$ is. This
  is a twist with $\theta\ne\mathrm{id}$ in general that satisfies every
  hypothesis of the twist theorem.

## The canonical $L^2$

Here $F$ is a number field and $G$ an affine group scheme over $F$, locally of
finite type, connected reductive (`hG`) and smooth of relative dimension $d$
(`hsmooth`).

- The representation is `canonicalL2RightAction F G centralSplitTorusCharacter hG`,
  the right regular representation of $G(\mathbb A_F)$ on
  $L^2([G])$ = `Lp ℂ 2 (canonicalMeasure F G)`; it preserves norms by
  `norm_canonicalL2RightAction`.
- The Lie group $L$ is `InfiniteAdelicGroupPoints F G`, that is $G(F_\infty)$,
  with the charts `InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth`
  modelled on `InfiniteAdelicGroupPoints.smoothModel F d`, the Lie group
  structure `InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth`, and the real
  structure of the archimedean completions given by
  `InfinitePlaceGroupPoints.completionRCLike`. The structure of finite
  smoothness required by `Selection` is obtained from the smooth one by
  `LieGroup.of_le`. These structures are local to each declaration.
- The homomorphism $\iota$ is `ofInfinite F G`, the inclusion of $G(F_\infty)$
  into $G(\mathbb A_F)$ with finite component $1$.

Definitions and results:

- `CanonicalInfinitesimalCharacter F G hsmooth` is the type of $\mathbb C$-algebra
  homomorphisms from the centre of the complexified enveloping algebra of the Lie
  algebra of $G(F_\infty)$ to $\mathbb C$, the infinitesimal characters $\nu$.
- `canonicalSelectedParts F G hG hsmooth ν K GV c` is
  `selectedParts` for these data: the isotypic parts of $L^2([G])$ of the
  irreducible closed invariant subspaces $V$ with a nonzero $K$-fixed smooth
  vector, on whose smooth vectors the centre acts by $\nu$, and on whose
  $K$-fixed vectors the double-coset sums over $KgK$, $g\in GV$, act by $c(g)$.
  Here $K\le GV$ are subgroups of $G(\mathbb A_F)$ in the roles of $K^V$ and
  $G(\mathbb A^V)$, and $c:G(\mathbb A_F)\to\mathbb C$ in the role of $c^V$.
- `canonicalSelectedSubspace F G hG hsmooth ν K GV c` is the closure of the sum
  of the selected isotypic parts.
- `canonicalSelectedSubspace_le_discretePart`: it lies in the discrete part of
  $L^2([G])$.
- `canonicalSelectedSubspace_invariant`: it is invariant under right
  translations.

## Twists of the canonical $L^2$

Let $\theta$ be a topological group automorphism of $G(\mathbb A_F)$ with the
hypotheses of `canonicalTwistIsometry`: it preserves the norm-one subgroup
$G(\mathbb A_F)^1$ (`hN`) and the subgroup `canonicalRationalSubgroup F G`
(`hC`), its restriction to $G(\mathbb A_F)^1$ preserves the rational norm-one
subgroup (`hR`), and the induced automorphism of the norm-one quotient preserves
its Haar measure (`hθν`). The twist is $I_\theta\varphi=\varphi\circ\theta^{-1}$.

- `twistCovariant_canonicalTwistIsometry`: $I_\theta$ is a twist for $\theta$
  with trivial character, $R(\theta g)I_\theta=I_\theta R(g)$; this is
  `canonicalTwistIsometry_rightAction`.
- `canonicalTwistIsometry_mem_canonicalSelectedParts`: assume $\theta(K)=K$,
  $\theta(GV)=GV$ and $c(\theta g)=c(g)$ for $g\in GV$; let $\theta_L$ be a group
  automorphism of $G(F_\infty)$, smooth with smooth inverse, with
  $\iota\circ\theta_L=\theta\circ\iota$; let $\varphi$ be an algebra
  endomorphism of the complexified enveloping algebra with
  $\varphi(a\otimes X)=a\otimes d\theta_L^{-1}(X)$ on generators, mapping the
  centre into itself, with $\nu\circ\varphi=\nu$ on the centre. Then
  $I_\theta(E)$ is a selected isotypic part whenever $E$ is. This is the
  case $\omega=1$ of the source's hypotheses: $c^V$ is $\hat\theta$-invariant and
  $\theta(\nu)=\nu$.
- `canonicalTwistIsometry_refl_mem_canonicalSelectedParts`: **the ordinary
  comparison.** For $\theta=\mathrm{id}$ (given the four hypotheses of
  `canonicalTwistIsometry` for the identity), $I_\theta$ maps selected isotypic
  parts to selected isotypic parts, with no hypothesis on $K$, $GV$, $c$ or $\nu$.
  It follows from `twistImage_mem_selectedParts_of_commute`.
- `canonicalRepresentationIsometry_ofFinite_mem_canonicalSelectedParts`: **an
  inner twist.** Let $K\le GV$ and let $b\in G(\mathbb A_{F,f})$ be such that
  `ofFinite F G b` commutes with every element of $GV$ (for instance $b$
  supported at the finite places of $V$ and $GV$ the points outside $V$). Then
  $R(b)$ is a twist for $\mathrm{Ad}\,b$, it maps selected isotypic parts to
  selected isotypic parts, and it fixes every isotypic part. The commutation of
  $b$ with $G(F_\infty)$ is `factors_commute`.

## Scope

The Hecke condition uses finite double-coset sums, as in `Selection`; the
measure-theoretic Hecke algebra of $K^V$-bi-invariant functions does not appear.
The subgroups $K$ and $GV$ and the function $c$ are parameters; this module does
not construct $K^V$, $G(\mathbb A^V)$ or the unramified characters from the
places of $F$.
