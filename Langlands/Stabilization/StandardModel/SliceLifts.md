# Lifting the commuting Weyl group

`RegularSlice.Pinned` requires each ambient simple root to restrict to a positive root of the neutral centralizer. With a compatible order on the two tori this implies `RegularSlice.Lifts`.

A Weyl element commuting with the twist is represented by an ambient normalizer element $x$ whose conjugation changes the component representative only by a torus factor. This follows from the exact kernel of the chart action. `SliceProjection.fixed_normalizer` then shows that $x$ normalizes the slice torus.

On the slice take the chamber functional after applying $x$. Maximize it on the Weyl orbit of the sum of positive roots of the centralizer. A simple reflection changes this sum by twice a simple root, so the maximizing Weyl element, represented by $y$ in the neutral centralizer, makes the functional nonnegative on every simple root and hence every positive root. Thus $xy$ sends every ambient simple root to a positive root by restriction, regularity of the chamber functional and the pinning assumption. The word criterion forces its ambient Weyl action to be the identity. Consequently $y^{-1}$ is the required lift.
