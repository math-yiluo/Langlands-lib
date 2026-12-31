# Realizing a prescribed elliptic maximal torus

`markedTorus` proves `MarkedTorusStatement`, the assertion about changing the
marked torus in Labesse IV.3.2. Fix an elliptic endoscopic pair with a
realization and an elliptic maximal torus $i$ in its endoscopic group.

`endoscopicTorusModel` and `endoscopicTorusGeometric` give the two torus
properties needed for the given chart. The fixed Weyl group theorem
`fixedWeyl` provides the lifts used in `weylLiftOfFixed`. Applying
`regularWeylOfLift` and `regularWeylReduction` realizes the Weyl twist
by a twist-fixed conjugator. Thus `markedFrameOfData` gives a geometric
frame for the prescribed embedding. Using transport of the pre-endoscopic
complexes, `markedIndexOfFrame` gives a new index and a geometric
comparison from it to the original one.
The new coinvariant torus is rationally isomorphic to the domain of $i$.
Under this isomorphism its endoscopic roots agree with those of $i$, and
its inclusion via $i$ agrees with the original marking up to geometric
conjugacy through the comparison.

`occursOfMarkedIndex` pulls the original descended character back along the
canonical isomorphism of adelic class groups. Composing with the map to the
pre-endoscopic complex gives the character of the new pair. The geometric
and pre-endoscopic character results allow `fixedTateTransport` to compare
the two evaluations on fixed cocharacters. Together with the matching of
geometric characters in `markedIndexOfFrame`, this gives the required induction
identity for the pullback.

The new realization uses the original group and the embedding obtained
from $i$. The root equality and conjugacy above give the root and centrality
conditions. The identity isomorphism of this group, with the same geometric
conjugator, then witnesses the required occurrence.
