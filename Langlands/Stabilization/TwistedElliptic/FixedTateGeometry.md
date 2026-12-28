# The displacement on the fixed covering torus

This module constructs the common torus needed for `FixedTateTransportStatement`.
The central point is to impose agreement modulo the image of the
pre-endoscopic lattice. Strict agreement of two cocharacters under a geometric
lift need not be a Galois-stable condition.

## Geometric conjugation

For a geometric morphism $f$ and $\sigma\in\operatorname{Gal}(\bar F/F)$,
`conjHom` chooses a conjugate by the descent-point identity. The existence
lemma `exists_frame` works over arbitrary schemes and follows from
`descentPoint_comp_descentConjugate`. The identity says that evaluating the
conjugate and then changing the structure of the test scheme has the same
effect as first changing that structure and then evaluating $f$.
`conjHom_rational` specializes the identity using `descentPoint_rationalConjugate`.
For commutative groups `conjugate` is the same construction in additive
morphism notation. Testing on the multiplicative group, `transport_comp`
and `action_comp` give $\sigma(f\circ x)={}^\sigma f\circ\sigma x$ for
cocharacters $x$. On geometric points `conjugate_at` gives
${}^\sigma f(\sigma z)=\sigma f(z)$.

## Restricting the displacement

Fix good indices $I,J$, a geometric lift $b$ and a correction $B$ as in
`EndoscopicTransport`. Use $U_I,U_J$ for the two fixed tori in the simply
connected covers, $j_I,j_J$ for their inclusions and $A_J$ for the torus of
`J.P`. The following maps are over the algebraic closure.

* $m$ (`move`) is $b_b\circ j_I$ into the covering torus of $J$.
* $s$ (`step`) is the composite $A_J\to U_J\to T_{J,\mathrm{sc}}$.
* $a_\sigma$ (`correction`) is $B.Z_\sigma\circ r_I\circ j_I$ into $A_J$,
  with $r_I$ the map from the covering torus to the ambient torus.

`step_injective` gives injectivity of $s$ on cocharacters by the defining
property of `LatticeTorus` and injectivity of $j_J$ there. The main identity
`move_conjugate` is
$$ {}^\sigma m = m + s\circ a_\sigma . $$
To prove it, compose with $r_J$ and compare geometric points. The cover square
for $b$ identifies the two terms involving $m$ with those in `B.displacement`.
The extra term through the quotient vanishes by `fixed_point`, an application
of `EndoscopicTorus.fixed_zero`. The resulting equality of morphisms follows
from `WeylPoints.hom_ext_atGeom`. Finally, split tori admit testing by
cocharacters, on which `EndoscopicTorus.r_injective` cancels $r_J$.

## A common source

`relation` is the lattice of pairs $(x,y)\in X(U_I)\times X(U_J)$ for which
$m x=j_J y+s z$ for some $z\in X(A_J)$. It is a submodule by additivity.
The displayed conjugation identity shows that $\sigma z-a_\sigma(\sigma x)$
witnesses membership for $(\sigma x,\sigma y)$, proving `relation_stable`.

Apply `realize_pairs` from `FixedTateLattice` to get an anisotropic torus $S$
with rational projections $p,q$ realizing this lattice. A pair satisfying
`MatchesFixed` lies in it with $z=0$, hence lifts to a cocharacter of $S$.
Every cocharacter of $S$ maps under $m p-j_J q$ into the image of $s$. Its
preimage is unique by `step_injective`. The resulting map of cocharacters is
additive and `IsSplitTorus.exists_hom_of_cocharacterMap` realizes it by a
geometric homomorphism $k:S_{\bar F}\to (A_J)_{\bar F}$ (`factor`). Thus
$$ m p=j_J q+s k,\qquad {}^\sigma k=k+a_\sigma p . $$
The second equality follows by applying $\sigma$ to the first one on
cocharacters, using `move_conjugate`, and cancelling $s$ there
(`conjugate_factor`). The theorem `common` collects $S,p,q$, the lifted
cocharacter, $k$ and the two identities.
