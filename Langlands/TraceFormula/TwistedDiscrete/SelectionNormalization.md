# Normalizations of the selected discrete term

This module records two normalizations that Mœglin–Waldspurger attach to the selected
discrete representation $\pi_{\mathrm{disc},\nu}(c^V)$: the twist by a unitary character
$\lambda$, and the scalar $|\det(1-\theta)_{|\mathcal A_G/\mathcal A_{\tilde G}}|^{-1}$.
It works with the abstract selection of `Langlands.TraceFormula.TwistedDiscrete.Selection`
(`IsSelectedIrreducible`, `selectedSubspace`) and the integrated operators of
`Langlands.Representation.Unitary.IntegratedOperator`.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed p. 1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`):

- $\pi_{\mathrm{disc},\nu}(c^V)$ is the product of the scalar
  $|\det(1-\theta)_{|\mathcal A_G/\mathcal A_{\tilde G}}|^{-1}$ with the sum of the selected
  subrepresentations; the scalar is put in so that the formulas are compatible between
  $\tilde G$ and its Levi spaces.
- For $\lambda\in i\mathcal A_{\tilde G}^*$, extended to a unitary character of
  $\tilde G(\mathbb A_F)$ trivial on $G(\mathbb A_F)^1$,
  $\pi_{\mathrm{disc},\nu,\lambda}(c^V)=\pi_{\mathrm{disc},\nu}(c^V)\otimes\lambda$; outside
  $V$ the spherical Hecke algebra then acts by $c^V\otimes\lambda$ instead of $c^V$.

Here $\mathcal A_{\tilde G}$ is the subspace of $\mathcal A_G$ fixed by $\theta$, so
$\mathcal A_G/\mathcal A_{\tilde G}=\mathcal A_G/\ker(1-\theta)$.

## The twist by a unitary character

$G$ is a group, $H$ a complex inner product space, $\rho$ a representation of $G$ on $H$
and $\chi:G\to S^1$ a unitary character (the source's $\lambda$).

- `characterTwist ρ χ` is $\rho\otimes\chi:g\mapsto\chi(g)\rho(g)$
  (`characterTwist_apply`); it preserves norms when $\rho$ does (`norm_characterTwist`).
- `characterTwist_invariant_iff`, `isIrreducibleSubrepresentation_characterTwist_iff`: a
  subspace is invariant, resp. an irreducible closed invariant subspace, for $\rho\otimes\chi$
  exactly when it is for $\rho$.
- `characterTwist_fixed_iff`: for $\chi$ trivial on $K$, the $K$-fixed vectors of
  $\rho\otimes\chi$ and of $\rho$ coincide.
- `character_eq_of_isDoubleCosetTransversal`: a character trivial on $K$ takes the value
  $\chi(g)$ on every element of a transversal of $KgK/K$.
- `hasSphericalCharacter_characterTwist_iff` (the Hecke side of the twist): for $\chi$
  trivial on $K$, the double-coset sums over $KgK$, $g\in G_V$, act on the $K$-fixed vectors
  of $\rho\otimes\chi$ in $V$ by $g\mapsto\chi(g)c(g)$ exactly when they act on the $K$-fixed
  vectors of $\rho$ by $c$. This is the replacement of $c^V$ by $c^V\otimes\lambda$.
- `integratedIsometricAction_characterTwist`: for a measure $\mu$ on $G$ and an integrable
  $f$ with $\chi f$ integrable,
  $$\int_G f(g)\,(\rho\otimes\chi)(g)\,d\mu(g)=\int_G \chi(g)f(g)\,\rho(g)\,d\mu(g).$$
  The twist by $\lambda$ is thus absorbed into the test function $f\mapsto\chi f$.

## The selection after a twist

Here $L$ is a Lie group with a homomorphism $\iota:L\to G$ (in the canonical setting
$L=G(F_\infty)$), $\nu$ an infinitesimal character, $K\le G$ and $G_V\le G$ subgroups and
$c:G\to\mathbb C$.

- `archimedeanAction_characterTwist`: if $\chi\circ\iota=1$, the archimedean actions of
  $\rho\otimes\chi$ and $\rho$ coincide.
- `hasInfinitesimalCharacter_congr`: the infinitesimal character condition depends only on
  the archimedean action.
- `isSelectedIrreducible_characterTwist_iff`: for $\chi$ trivial on $K$ and on $\iota(L)$,
  $V$ is selected for $(\rho\otimes\chi,\nu,\chi c)$ exactly when it is selected for
  $(\rho,\nu,c)$.
- `selectedSubspace_characterTwist` ($H$ complete): under the same hypotheses the selected
  subspaces coincide,
  $\mathrm{selectedSubspace}(\rho\otimes\chi,\chi c)=\mathrm{selectedSubspace}(\rho,c)$.

In the source, $\lambda$ is nontrivial on $\mathcal A_{\tilde G}\subset G(F_\infty)$ in
general, and the twist shifts the infinitesimal character on the Lie algebra of
$\mathcal A_{\tilde G}$. That shift is not formalized here: the two selection results
assume $\chi\circ\iota=1$, which covers the characters of $G(\mathbb A_F)$ trivial at
infinity. The Hecke-side statement and the absorption into the test function need only
$\chi$ trivial on $K$ (in the source, $\lambda$ is trivial on $G(\mathbb A_F)^1\supseteq K^V$).

## The central determinant

$A$ is a real vector space (the source's $\mathcal A_G$) and $\theta_a:A\to A$ a linear map
(the action of $\theta$).

- `centralQuotientMap θa` is the map induced by $1-\theta_a$ on $A/\ker(1-\theta_a)$
  (`centralQuotientMap_mk`).
- `centralDeterminant θa` is $|\det(1-\theta_a)_{|A/\ker(1-\theta_a)}|$.
- `centralDeterminant_one`: for $\theta_a=1$ the quotient is zero and the central
  determinant is $1$, so the scalar is trivial in the ordinary case.
- `sub_apply_eq_zero_of_pow_eq_one`: if $\theta_a^n=1$ with $n>0$ and $(1-\theta_a)x$ is
  fixed by $\theta_a$, then $x$ is fixed by $\theta_a$.
- `centralDeterminant_pos` ($A$ finite-dimensional, $\theta_a^n=1$, $n>0$): the central
  determinant is positive, so $|\det(1-\theta)_{|\mathcal A_G/\mathcal A_{\tilde G}}|^{-1}$
  is defined. The proof shows that the induced map is injective, using
  `sub_apply_eq_zero_of_pow_eq_one`.

The module defines the scalar only; it does not multiply any operator by it. Since the
integrated operator is linear in the test function, the scalar can be carried by the test,
as $(\mathrm{centralDeterminant}\ \theta_a)^{-1}f$.
