# The parameter set for twisted semisimple stable classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.1, pp. 749–751, describe a parameter by a torus coordinate
and a Weyl cocycle. `MW.Stab` is their set of conjugacy classes. The
construction here uses the quasi-split chart and the Borel description
of the positive roots of the connected centralizer on p. 749.

## Coordinates

`MW.Frame` uses a maximal torus $T$ in a preserved Borel pair in the
quasi-split group. The Borel is Galois stable. The twist preserves a
splitting by the definition of `QuasiSplitChart`. The frame requires
faithfulness of the twist-fixed Weyl action on $T_\theta$ and the existence
of twist-fixed representatives in the normalizer. Existence of such a
frame is part of `MWParametersStatement`. The use of `EndoscopicTorus`
provides the coinvariant torus without imposing ellipticity or choosing
an endoscopic character.

Write $q$ for a representative in $T$ of a point $\mu$ of $T_\theta$.
The geometric twisted origin identifies the contracted product of p. 749
with this torus of geometric points. The translation in the descent law
of `TwistedInnerForm` is $z_\sigma^{-1}$. Its image in the torus is the
inverse of `centralTwist`, whose cocycle law follows from `defect_eq`.
Thus condition (1) in `MW.Raw` is
$$
 \omega_\sigma(\sigma\mu)=[z_\sigma]\mu.
$$
The cocycle is locally constant with values in the finite twist-fixed
Weyl group. Its cocycle law makes $\rho_\sigma=\omega_\sigma\sigma$
a homomorphism on the torus (`Raw.action`). The coefficient character
of the twisted space does not enter VII.1.1's conditions on the pair.

`Frame.lift` takes a twist-fixed normalizer representative and adjusts it
by a torus element using `conorm_eq_iff`. Consequently `Raw.transport`
realizes (1) at every lift $q$ by some $n$ with
$$
 n\sigma(q)\theta(n)^{-1}=z_\sigma q.
$$
The central factor leaves the centralizer unchanged. Condition (2) asks
that one can choose the transport to preserve the positive roots. In
`Raw.Positive` this means that $g\mapsto n\sigma(g)n^{-1}$ preserves
membership in $B$ on the connected centralizer $G_q$. Indeed its Borel
is $B\cap G_q$ and its maximal torus is $(T^\theta)^\circ$. This also
specifies the chamber when the ambient restricted system is nonreduced.
`Frame.localWeyl` uses the normalizer representatives in $G_q$ for
$W(\mu)$. Here the normalizers are required to normalize $T$ and
intertwine its twist, as in the realization inside $W^\theta$.

## Quotient and normalization

`Raw.Carries` transports $\mu$ and intertwines $\rho$. The lemma
`carries_iff` gives exactly the formula
$\omega'_\sigma=w\omega_\sigma\sigma(w^{-1})$ for the Weyl action.
Composition and inversion of intertwiners give an equivalence relation.
`MW.Parameter` imposes (2) and `MW.Stab` takes its quotient by conjugacy.
`class_eq_iff` identifies equality in the quotient with existence of an
intertwiner.

`MWParametersStatement` also asserts independence of $W(\mu)$ from the
lift, uniqueness and existence of a positive representative in each
pointwise left-coset class (3), and the two equivalences of (4) on
p. 750. In `BasedConjugate` the Weyl representative carries the positive
systems. `ConjugateModulo` allows pointwise left multiplication by
$W(\mu')$ after conjugation. These assertions concern the parameter set
itself. Realization by rational elements is a separate issue in VII.1.2–3.
