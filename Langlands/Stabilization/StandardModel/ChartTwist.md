# Transport under a component

This module supplies the root datum computations needed to recognize the action of a component on a based torus. The character lattice action respects composition and depends only on conjugation on the torus. In particular it normalizes the connected reflection group by `ChartWeyl.Data.image`.

Suppose the action carries a root to another root. The conjugate of the first reflection sends the second root to its negative. Applying the coroot transport law in the reflection group to that negative root recovers the original coroot functional in the new coordinates. If the first root is simple and the chamber is preserved, the conjugate reflection preserves positivity except at the image root. Were the image not simple, the conjugate would send every simple root into the positive cone. The word criterion in `SimpleReflectionWords` would then make it the identity, contradicting its effect on the image root.
