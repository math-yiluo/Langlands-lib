# Pullback of the character for a new marking

`markedTorusReduction` proves `MarkedTorusReductionStatement` from
`MarkedTorusSteps`. All six hypotheses remain explicit in that statement.

Let $i:U\to H$ be the prescribed elliptic maximal torus of the realization of
$A$. Apply `MarkedIndexStatement` with the pair and transport hypotheses to
obtain a good index $I$, a comparison $w$ with $J=A.I$, a lift, and a marking
$f:S_I\simeq U$, where $S_I$ is the coinvariant torus. These are the data
of `A.HasMarkedIndex i`. The rest of the argument, `occursOfMarkedIndex`,
uses this witness for the given embedding. Functoriality in
`EndoscopicTransportStatement` supplies the continuous canonical isomorphism
$C$ of degree zero pre-endoscopic cohomology groups for $w$.

Write $q_I$ for `toPre I.P`. The auxiliary result `continuous_toPre` uses the
coinduced group topologies. The group topology on the source induced by $q_I$
makes the edge map continuous, since its composite with $q_I$ is precisely
`preEdge I.P`. The universal property of the source topology gives continuity
of $q_I$. Thus $\psi= A.D.\mathrm{character}\circ C$ is a continuous character,
as is $\psi\circ q_I$. The latter defines the pair $E$ with torus `I.T`.

For a fixed cocharacter $\nu$ and a class $c$ in its Tate graph, choose a
matching $\nu'$ with the same geometric character value using the lift. Form
$d$ by applying `tateEquiv` for $J$ to the coinvariant class of $\nu'$.
`GeometricCharacterStatement` supplies this isomorphism and `tateEquiv_iff`
puts $d$ in the required graph. Now `FixedTateTransportStatement`, applied
with the geometric character and pre-character hypotheses, gives
$$ C(q_I(u_I(c)))=q_J(u_J(d)), $$
where $u$ denotes `fromFixed`. Applying the descended character of $A$, then
using `A.D.descends` and `A.D.induces`, proves `E.Induces I.κ` after inclusion
of the unit circle in the complex units. Anisotropy of the pre-endoscopic
torus follows from `preTorus`, using Galois stability of the pre-lattice and
ellipticity of $I$. This completes the descent data for $E$.

Use $H$ itself as the group and $i\circ f$ as marking. Maximality is preserved
by the source isomorphism and the geometric hypothesis supplies the root
pairs. For centrality, `central_of_related` uses the ambient conjugation
underlying $w$. A central point is unchanged by this conjugation, so the
original realization takes the corresponding conorm to the centre of $H$.
The geometric conjugation relating the two markings also fixes this point.
The new realization therefore satisfies the centrality requirement. The
identity of $H$, the given geometric conjugating point and $f$ now witness
`Occurs`, with `Carries` witnessed by $C$ and the definition of $\psi$.
