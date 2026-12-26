# Varying the marked torus

This module separates two inputs to the second assertion of Labesse IV.3.2 as
formulated by `MarkedTorusStatement` in `EndoscopicEquivalenceSteps`. The statements here are
internal to the comparison argument. They distinguish the geometric character
on the cocharacter lattice from the character on adelic cohomology.

## Transferring the marking

Fix a quasi-split chart $L$ over a number field $F$ and an elliptic endoscopic
pair $A$ with realization $H$. Write $J=A.I$ for its `PreIndex`. For such an index
$I$, let $U_I$ be the fixed torus `I.T.Usc` in the simply connected cover,
$j_I$ its inclusion into the covering torus and $S_I$ the coinvariant torus
`I.T.coinv`. For a lift $b$ of a comparison $w:S_I(\bar F)\to S_J(\bar F)$,
`PreIndex.Lift.MatchesFixed` requires equality of geometric morphisms
$$ b_b\circ j_I\circ\nu=j_J\circ\nu' $$
where $b_b$ is the isomorphism of covering tori `b.b` and $\nu,\nu'$ are
cocharacters of the fixed tori. This definition makes sense over any field.

`MarkedIndexStatement` assumes `EndoscopicPairStatement` and
`EndoscopicTransportStatement`. For every elliptic maximal $F$-torus
$i:U\to H$ it asks for a good index $I$ and a map $w$ related to $J$ in the
sense of `PreIndex.Related`. Thus the ambient conjugation respects the twists,
the geometric isomorphism matches the endoscopic root and coroot pairs, and
each Galois discrepancy lies in the endoscopic Weyl group of $J$. For some
lift $b$, every $\nu$ must have a matching $\nu'$ with
$\kappa_I(\nu)=\kappa_J(\nu')$. Finally an $F$-isomorphism $f:S_I\to U$ must
identify the root and coroot pairs for $i\circ f$ with those of $I$.
On geometric points, $i\circ f$ must equal the original marking composed
with $w$ and conjugated by a single element $y\in H(\bar F)$.

This formulation comes from seeking the new realization inside $H$ itself.
It leaves the new adelic character unspecified. Even the centrality condition
in `EndoscopicTorus.Realization` follows from ambient conjugation and the
centrality condition for $A$.

## Comparing the two characters

`FixedTateTransportStatement` assumes `GeometricCharacterStatement` and
`PreCharacterStatement`. Let $I,J$ be good indices and $C$ a canonical
transport for a related $w$. For any lift $b$ and matching cocharacters,
let $c,d$ be their respective classes in the graphs `Adelic.TateImage`.
Writing $q_I$ for `toPre I.P` and $u_I$ for `I.T.fromFixed`, the assertion is
$$ C(q_I(u_I(c)))=q_J(u_J(d)). $$
Both sides lie in the degree zero cohomology of the pre-endoscopic complex
for $J$. The equality is formulated there because a geometric lift need not
be defined over $F$ on the individual fixed tori.

`MarkedTorusReductionStatement` says that the four named assumptions together
with the two statements above imply `MarkedTorusStatement`. Indeed, the
condition `EllipticEndoscopy.Carries` prescribes the new descended character
as $\psi_J\circ C$, and `EndoscopicPair.Descends` then prescribes the character
of the pair as $\psi_J\circ C\circ q_I$. Evaluating on $u_I(c)$ gives the
value required by `EndoscopicPair.Induces` by the displayed equality and
the equality of the geometric characters. This is the reason for the precise
compatibility in `FixedTateTransportStatement`. The module states the inputs
and the implication without proving them.
