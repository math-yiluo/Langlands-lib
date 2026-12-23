# Isolating the inducing stabilizer in a Weyl sum

Fix semistandard spectral data for a connected reductive group over a nonarchimedean local field, with split components of the Levi models, quotient Haar measures, compact pictures and normalized Weyl comparison data as in `RGroupWeylPacket`. Assume the relative Weyl group is finite and that the split valuation image has finite index at the chosen parabolic. The split component models are affine, the images on points are normal, and the Levi quotients are equipped with Borel structures.

Let $t=(P,\mathcal O)$, let $A$ be an actual representative of an inducing class in $\mathcal O$, and choose a compact Weyl lift $n_w$ for each relative Weyl class from the Levi to itself. The assertion holds for any such indexed family of lifts, even without requiring the class of $n_w$ to be $w$.

`FixesInducing` means that the conjugate of $A$ by a lift is equivalent to $A$. On a vector $z$ of the product-induced coefficient space at $A$, `stabilizerTerm` is zero if this condition fails. When it holds, the term is the normalized fiber comparison at $A$ followed by the coefficient transport back to $A$ along a chosen inducing equivalence. `stabilizerSum` adds these terms over all the indices.

`WeylIsolationStatement` asserts that for each $z$ there exists a coherent smooth section $v$ at $t$ taking value $z$ at $A$, such that each `packetSummand` at the original orbit, evaluated at $A$, equals the corresponding `stabilizerTerm`. Thus the full `packetSection` evaluated there gives `stabilizerSum`.

This internal application of finite smooth interpolation to the comparisons in `RGroupWeylPacket` separates the stabilizer of an individual representation from the possibly larger stabilizer of its unramified orbit.
