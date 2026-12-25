# Proof of the ellipticity calculation

`torusElliptic` proves `TorusEllipticStatement`. Throughout, write $d$ for
the covering homomorphism, $K$ for its kernel, $T$ for its image and $s$
for the chosen lift of the component. The image is commutative, so all
$t\in Ts$ induce the same sign action.

## Necessity of inversion

Suppose a coordinate is fixed. Its copy of $\mathbb C^\times$ maps into
$C=Z_T(t)$. Its image is connected and contains the identity, so it lies
in $C^0$ and, by commutativity, in the centre of $C^0$. Ellipticity makes
this centre finite. The continuous map into a finite Hausdorff space is
constant, so the coordinate maps into $K$. Applying the same argument to
$K$ would make the original coordinate inclusion constant. Evaluating at
$-1$ contradicts this. These are `torus_constant` and `all_negative`.

## Inversion and the centralizer

When every coordinate is inverted, $C$ consists of the elements of $T$
with square one. The squaring map $p$ on the covering torus is surjective because
each nonzero complex coordinate has a nonzero square root. Its kernel
is a product of $q$ copies of the second roots of unity. The count in
`centralizer_card` uses
$$d^{-1}(C)=p^{-1}(K),\qquad |K|\,|C|=2^q |K|.$$
The auxiliary lemma `card_preimage` restricts each homomorphism to the
preimage and counts its fibres. Lean's `Nat.card` permits the count
before proving finiteness of $C$. Cancelling the positive order of $K$
gives a nonzero cardinality, hence finiteness. The identity component of
the finite matrix subgroup is trivial.

Every $t\in Ts$ has the form $d(z)s$. Choosing $w$ with $w^2=z$ gives
$t=d(w)^2s=d(w)s d(w)^{-1}$, because $s$ inverts $d(w)^{-1}$. Thus every
element of the component is conjugate to $s$ by $T$ (`conjugate`).
Also $s^2\in Z_T(s)$, giving $s^4=1$ and hence $t^4=1$.
The separable polynomial $X^4-1$ annihilates the corresponding linear
operator. Thus each $t$ is semisimple. Together with the centralizer
calculation this proves `PlaneAction.elliptic_iff`.

The uniqueness clause of `EllReps`, applied to the elliptic element $s$,
gives a singleton in the inversion case, since every representative is
conjugate to $s$ (`representatives`). In the other case its membership
condition forces the empty set.
Evaluating the finite sum `eWeight` in these two cases proves the formula.
