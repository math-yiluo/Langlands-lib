# Twist stability of the selection when θ(ν) = ν + dω

The module `Langlands.TraceFormula.TwistedDiscrete.Selection` proves that the twisted unitary
$U$ of the twisted comparison carries selected subrepresentations to selected ones
(`IsSelectedIrreducible.map_twist`) under the assumption that the character $\omega$ is trivial on
the archimedean group, where the source's condition $\theta(\nu)=\nu+d\omega$ reduces to
$\theta(\nu)=\nu$. This module removes that assumption, using the shift
$X\mapsto X+d\omega(X)$ of `Langlands.TraceFormula.TwistedDiscrete.SelectionCharacterShift`.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
p. 1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`): « Aux places archimédiennes, on fixe
$\nu$ un caractère infinitésimal tel que $\theta(\nu)=\nu+d\omega$ », and $c^V$ is
$\omega,\hat\theta$-invariant.

## Statements

$G$ is a group, $H$ a complex inner product space, $\rho$ a norm-preserving representation of $G$
on $H$, $\theta$ an automorphism of $G$ preserving $K$ and $G_V$, $\chi:G\to S^1$ a unitary
character (the source's $\omega$) trivial on $K$, and $U$ a linear isometric equivalence with
$\rho(\theta g)U=\chi(g)\,U\rho(g)$ (`TwistCovariant ρ θ χ U`). $L$ is a Lie group with
$\iota:L\to G$, $y\mapsto\chi(\iota y)$ is smooth, $\theta_L$ is an automorphism of $L$, smooth
with smooth inverse, with $\iota\circ\theta_L=\theta\circ\iota$, and $\varphi$ is an algebra
endomorphism of the complexified enveloping algebra, preserving the centre, with
$\varphi(\iota(a\otimes X))=\iota(a\otimes d\theta_L^{-1}X)$. The Hecke character satisfies
$c(\theta g)=\chi(g)c(g)$ on $G_V$.

- `shiftedCentral I hχ φ hφc z` is the central element $(X\mapsto X+d\chi(X))(\varphi(z))$
  (`coe_shiftedCentral`).
- `IsSelectedIrreducible.map_twist_of_contMDiff`: if $\nu$ takes the same value on
  `shiftedCentral I hχ φ hφc z` and on $z$ for every central $z$, the image $UV$ of a selected
  irreducible $V$ is selected.
- `selectedSubspace_map_twist_le_of_contMDiff`: under the same hypotheses $U$ maps the selected
  subspace into itself.
- `twistImage_mem_selectedParts_of_contMDiff`: $U$ maps selected isotypic parts to selected
  isotypic parts.

The condition on $\nu$ is the Lean form of $\theta(\nu)=\nu+d\omega$: $\nu\circ\varphi$ is the
transform of $\nu$ by $\theta$ and composing with $X\mapsto X+d\chi(X)$ adds $d\chi$, in the sense
explained in the Markdown of `SelectionCharacterShift`. When $\chi\circ\iota=1$ the shift is the
identity and the condition is the hypothesis `hν` of `IsSelectedIrreducible.map_twist`.

## Proof

On the archimedean group, $U$ intertwines $(\rho\otimes\chi)\circ\iota$ with
$\rho\circ\iota\circ\theta_L$: $U\,\chi(\iota y)\rho(\iota y)=\rho(\theta(\iota y))U=
\rho(\iota\theta_L y)U$. Since $\rho\otimes\chi$ and $\rho$ have the same smooth vectors
(`isSmoothVector_characterTwist_iff`), $U$ and $U^{-1}$ preserve smooth vectors
(`isSmoothVector_of_twistedIntertwining`). For central $z$ and a smooth $w=Ux$ with $x\in V$,
`envelopingAction_twistedSmoothMap` gives $z\cdot w=U(\varphi(z)\cdot_{\rho\otimes\chi}x)$, and
`envelopingAction_characterTwist` turns this into
$U\big((X\mapsto X+d\chi(X))(\varphi(z))\cdot_\rho x\big)=\nu(z)\,w$ by the infinitesimal
character of $V$ and the hypothesis on $\nu$. Irreducibility, the nonzero $K$-fixed smooth vector
and the Hecke character are carried over as in `IsSelectedIrreducible.map_twist`.
