# From the minimal pair to the action on standard subgroups

`Langlands.TraceFormula.TwistedParabolic.based` proves
[`BasedStatement`](BasedStatement.md) over any field. For a connected
reductive affine group $G$, a maximal split torus $i:T\to G$ and a generic
cocharacter $\nu$ of $T$, suppose that $\theta$ preserves $P_\varnothing$
and $M_\varnothing$. The proof first constructs a [based action](Based.md).
It then proves the three transport identities for **every** based action
of $\theta$.

## Restriction to the torus

By `standardParabolicEndpoints`, $M_\varnothing=Z_G(T)$ and
$P_\varnothing=P(i\circ\nu)$. On any test scheme, a point of $T$ maps
into $Z_G(T)$. Its image under $\theta$ still belongs to this centralizer,
so $\theta\circ i$ commutes with $i$ on all tests.
`IsMaximalSplitTorus.exists_factor_of_commute` factors $\theta\circ i$
through $i$. Since `IsMaximalSplitTorus.comp_iso` also gives maximality of
$\theta\circ i$, the factor is an isomorphism $e:T\to T$. Thus
$\theta\circ i=i\circ e$.

## Preservation of the simple system

Put $\eta=e\circ\nu$. By the square just proved and functoriality of dynamic
parabolics under $\theta^{-1}$, $P(i\circ\eta)$ is the inverse image of
$P(i\circ\nu)$ under $\theta^{-1}$. Stability of $P_\varnothing$ therefore
gives $P(i\circ\eta)=P(i\circ\nu)$.

Applying `RelativeRoot.nonnegative_rootSupport_of_parabolic_le` to each
inclusion shows that a relative root pairs nonnegatively with $\eta$ if and
only if it does with $\nu$. Both cocharacters are generic by
`isGenericCocharacter_of_transport_iff` and the hypothesis on $\nu$.
Consequently their positive roots agree, and so do the roots that cannot be
written as sums of two positive roots. Now
`simpleRelativeRoots_mem_of_transport_iff` identifies the simple system for
$\nu$ with that for $\eta$ by $a\mapsto a\circ e^{-1}$. This gives the
permutation `BasedAction.perm` on the original simple system.

## Transport for an arbitrary based action

Use the torus isomorphism $e$ of the given action. For a subset $J$ of
the simple roots, `standardCocharacter` supplies $z$ with zero pairing
on $J$ and positive pairing on the remaining simple roots. The identity

$$
\langle a\circ e^{-1},e\circ z\rangle=\langle a,z\rangle
$$

is `latticePairing_congr`. Hence $e\circ z$ vanishes on the image of $J$.
Each simple root outside that image has a simple preimage outside $J$, so
its pairing with $e\circ z$ is positive.

`standardCocharacter` now identifies the standard parabolic, Levi and
unipotent radical at the two indices with the dynamic parabolic, centralizer
and unipotent subgroup of $i\circ z$ and $i\circ e\circ z$, respectively.
Since $i\circ e\circ z=\theta\circ i\circ z$, dynamic functoriality gives
all three equalities with inverse images under $\theta$. They are equalities
of subgroup functors on arbitrary test schemes. In particular, a stable
index gives invariance of each of its three subgroups.
