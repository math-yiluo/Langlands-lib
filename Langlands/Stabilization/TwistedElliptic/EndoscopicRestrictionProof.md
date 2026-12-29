# Restriction at an elliptic special point

The argument follows the two maps in Labesse, *Stable twisted trace formula: elliptic terms*, §IV.3, p. 518. The first map compares torus classes with special classes. The second uses the factorization through a pre-endoscopic torus.

## Choosing the special datum

For a torus $T$ containing the point, keep the given stable model and use `SpecialData.resolutionAlignment_of_generation` with `fixedTorusGeneration` to construct an aligned resolution. The given special datum already carries a normalized volume. Applying `resolutionVolume` to it supplies an enlargement and a normalized volume for the aligned resolution at the same point. These data give the new special datum, and the identifications in the resolution supply its alignment with $T$.

## Restricting characters

For any alignment with the given elliptic special datum, `specialTorus` proves that $S_{\rm sc}$ is anisotropic and constructs the map $g:S_{\rm sc}\to U_{\rm sc}$ to the fixed torus. By `preCharacter`, the anisotropy gives the vanishing of the second cohomology of adelic classes needed in `surjective_toSpecial`. In a cocycle representing a special class, one can then remove its degree $-2$ component by dividing by a boundary. The alignment transports the other two components back to the torus complex. Continuity follows from the edge map topology.

For ambient compatibility, `innerLaws` supplies the lifted action, centrality, factorization and descent properties of the ambient group. With these properties, `exists_hasInnerAb` provides a value of inner abelianization on the special side. Transport by the inverse alignment using `InnerAb.map` gives a value on the torus side. Transporting any torus value forward gives the original value by `hasInnerAb_unique`. The identity `toSpecial_ambientToClasses` yields the required equality on classes.

## Lifting to the pre-endoscopic torus

Suppose a special character restricts to the given endoscopic character. By `toSpecial_fromFixed`, classes coming from the first cohomology of adelic classes of $S_{\rm sc}$ via $g$ map to the identity under `toSpecial`. In `lift_of_factor`, `geometricCharacter` and `preCharacter` supply the Tate–Nakayama comparison and its functoriality. They turn this identity into $\kappa(g_*\nu)=1$ for every geometric cocharacter $\nu$ of $S_{\rm sc}$. By the coroot comparison and integral generation, `preFactor` then factors $g$ over the base field through the pre-endoscopic torus. Composing the factorization with the inclusion of $U_{\rm sc}$ gives the square required by `Alignment.Lift`.
