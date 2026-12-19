# The shift of the infinitesimal character under a twist by a character

For a unitary character $\chi$ whose restriction to the archimedean Lie group is smooth, the
twist $\rho\otimes\chi$ acts on smooth vectors through the automorphism $X\mapsto X+d\chi(X)$
of the complexified enveloping algebra. Hence $\rho\otimes\chi$ has infinitesimal character
$\nu\circ(X\mapsto X+d\chi(X))$ on a subspace where $\rho$ has infinitesimal character $\nu$;
this is the shifted character $\nu+d\chi$ of the source. The module extends the twist results of
`Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization`, which assume $\chi$ trivial on
the archimedean group, to characters that are not trivial there.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1
(`moeglin-waldspurger-2016-twisted-stabilization-2`):

- printed p. 1205: « Aux places archimédiennes, on fixe $\nu$ un caractère infinitésimal tel
  que $\theta(\nu)=\nu+d\omega$ »;
- printed p. 1206: for $\lambda\in i\mathcal A_{\tilde G}^*$, extended to a unitary character of
  $\tilde G(\mathbb A_F)$, $\pi_{\mathrm{disc},\nu,\lambda}(c^V)=\pi_{\mathrm{disc},\nu}(c^V)\otimes\lambda$.
  Such a $\lambda$ is not trivial at the archimedean places, so the twist moves the infinitesimal
  character as well as the Hecke character $c^V$.

For a real functional $\ell$ on the Lie algebra that vanishes on brackets, $X\mapsto X+\ell(X)$
extends to an algebra automorphism of the complexified enveloping algebra that preserves its
centre. For a character $\nu$ of the centre, this module writes the source's $\nu+\ell$ as
$\nu\circ(X\mapsto X+\ell(X))$ restricted to the centre. Under the Harish-Chandra isomorphism
this translates the parameter of $\nu$ by $\ell$; the module neither uses nor proves that
description.

## The shift automorphism

$L$ is a Lie group modelled on a complete real normed space, $\mathfrak g$ is
`GroupLieAlgebra I L` and $\mathfrak U$ is the enveloping algebra of
$\mathbb C\otimes_{\mathbb R}\mathfrak g$. $\ell:\mathfrak g\to\mathbb C$ is a continuous real
linear map with $\ell([X,Y])=0$ for all $X,Y$.

- `complexFunctional ℓ` is the complex linear extension $c\otimes X\mapsto c\,\ell(X)$
  (`complexFunctional_tmul`); it vanishes on the brackets of $\mathbb C\otimes\mathfrak g$
  (`complexFunctional_lie`).
- `shiftLieHom ℓ hℓ` is the Lie algebra map $Z\mapsto\iota(Z)+\ell_{\mathbb C}(Z)\cdot1$ into
  $\mathfrak U$ (`shiftLieHom_apply`). It preserves brackets because scalars are central in
  $\mathfrak U$ (`lie_algebraMap_left`, `lie_algebraMap_right`) and $\ell_{\mathbb C}$ vanishes on
  brackets.
- `characterShift ℓ hℓ` is the algebra endomorphism of $\mathfrak U$ that the universal property
  gives: on generators $\iota(c\otimes X)\mapsto\iota(c\otimes X)+c\,\ell(X)$
  (`characterShift_ι`, `characterShift_ι_tmul`).
- `characterShift_neg`: the shift by $\ell$ undoes the shift by $-\ell$ (`neg_lie_eq_zero`
  supplies the bracket condition for $-\ell$). So the shift is an automorphism.
- `characterShift_mem_center`: the shift maps the centre into itself. `centerShift ℓ hℓ` is its
  restriction to the centre (`coe_centerShift`), and `centerShift_neg` says that the shift of the
  centre by $\ell$ undoes the shift by $-\ell$.

## Derivatives of a twist

$G$ is a group, $H$ a complex inner product space, $\rho$ a norm-preserving representation of
$G$ on $H$, $\chi:G\to S^1$ a unitary character and $\iota:L\to G$ a homomorphism, with
$y\mapsto\chi(\iota y)$ smooth (`hχ`). `archimedeanAction ρ hρ ι` is $y\mapsto\rho(\iota y)$.

- `twistDifferential I χ ι` is the differential $d\chi$ at the identity of $y\mapsto\chi(\iota y)$.
  It vanishes on brackets (`twistDifferential_lie`), by the Library's
  `Langlands.Geometry.Manifold.mvfderiv_character_lie`.
- `contMDiff_complex_smul`: the product of a smooth complex function and a smooth $H$-valued
  function on $L$ is smooth.
- `orbitMap_characterTwist`: the orbit map of $v$ for $\rho\otimes\chi$ is
  $y\mapsto\chi(\iota y)\,\rho(\iota y)v$.
- `isSmoothVector_characterTwist_iff`, `smoothVectors_characterTwist`: $\rho\otimes\chi$ and
  $\rho$ have the same smooth vectors.
- `lieDerivative_characterTwist`: on a smooth vector $v$,
  $$d(\rho\otimes\chi)(X)v=d\rho(X)v+d\chi(X)\,v.$$
- `envelopingAction_characterTwist`: on a smooth vector $v$, every $u\in\mathfrak U$ acts through
  $\rho\otimes\chi$ as `characterShift (twistDifferential I χ ι) _ u` acts through $\rho$.

## Infinitesimal character and selection

$\nu$ is a character of the centre of $\mathfrak U$, $K$ and $G_V$ are subgroups of $G$ and
$c:G\to\mathbb C$.

- `hasInfinitesimalCharacter_characterTwist_iff`: $\rho\otimes\chi$ has infinitesimal character
  $\nu\circ$`centerShift (twistDifferential I χ ι) _` on $V$ exactly when $\rho$ has
  infinitesimal character $\nu$ on $V$.
- `isSelectedIrreducible_characterTwist_iff_of_contMDiff`: for $\chi$ trivial on $K$, a subspace
  $V$ is a selected irreducible subrepresentation of $\rho\otimes\chi$ for the shifted
  infinitesimal character and the Hecke character $g\mapsto\chi(g)c(g)$ exactly when it is one of
  $\rho$ for $\nu$ and $c$.
- `selectedSubspace_characterTwist_of_contMDiff`: the corresponding selected subspaces are
  equal. With $\chi=\lambda$ this is the source's
  $\pi_{\mathrm{disc},\nu,\lambda}(c^V)=\pi_{\mathrm{disc},\nu}(c^V)\otimes\lambda$ at the level
  of the underlying subspaces: the twisted representation is selected by the shifted
  infinitesimal character and by $c^V\otimes\lambda$.

If $\chi\circ\iota=1$ then $d\chi=0$ and the shift is the identity; that case is
`isSelectedIrreducible_characterTwist_iff` and `selectedSubspace_characterTwist` of
`SelectionNormalization`.

## Proofs

- Derivative of a twist: the twisted orbit map is $B\circ P$ with
  $P(y)=(\chi(\iota y),\rho(\iota y)v)\in\mathbb C\times H$ and the bounded real bilinear map
  $B(a,w)=aw$. The chain rule, the derivative $B'(p)(q)=B(p_1,q_2)+B(q_1,p_2)$ of a bounded
  bilinear map, and the two projections (which recover $d\chi(X)$ and $d\rho(X)v$ from the
  derivative of $P$) give the formula, since $P(1)=(1,v)$.
- Smooth vectors: if $\rho(\iota y)v$ is smooth in $y$, so is its product with
  $\chi(\iota y)$; conversely $\rho(\iota y)v=\chi(\iota y^{-1})\,\chi(\iota y)\rho(\iota y)v$ and
  $y\mapsto\chi(\iota y^{-1})$ is smooth because inversion is.
- Enveloping action: induction over $\mathfrak U$ (`InfinitesimalCharacter.envInduction`).
  Scalars act by scalars on both sides; a generator $\iota(c\otimes X)$ acts through
  $\rho\otimes\chi$ by $c\,(d\rho(X)+d\chi(X))$, which is the action of its shift through $\rho$;
  products use that the two spaces of smooth vectors coincide; sums are immediate.
- Infinitesimal character: one direction is the enveloping-action identity applied to central
  elements. For the other, apply the hypothesis to `centerShift (-dχ) _ z` and use
  `centerShift_neg`.
