# The kernel of a restricted component character

`Langlands.Stabilization.Vanishing.localComponent` proves `LocalComponentStatement`, the connectedness step for the characters in Arthur, *A stable trace formula I. General expansions*, §9, pp. 118 and 126–127.

`onTorus_localPoint` uses the inverse identities of `unplace` to recover the same point in the ambient dual torus. For continuity, the source topology is induced by evaluation on the ambient character lattice $D.Y$. The target topology is induced by `pinnedCoordinates`, evaluation on $H.Y$. Given $y\in H.Y$, lift it to $x\in D.Y$ by surjectivity of `i.characters`. Evaluating the localized point at $y$ now agrees with evaluating the original point at $x$. This proves continuity coordinate by coordinate.

Since the map is a continuous homomorphism, it sends the connected component of one into the connected component of one. In the source, membership in `dualNeutral` provides a representative in that component with the given underlying torus point. In the target, `QuotientGroup.eq_one_iff` turns component membership into triviality of the projected class. Applying the local character and using preservation of the identity concludes the proof.
