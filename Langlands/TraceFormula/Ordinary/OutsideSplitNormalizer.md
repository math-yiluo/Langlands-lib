# Weyl conjugation on twisted split Frobenius lifts

This specializes the transport of adjoint weights in `OutsideNormalizer`
to the split diagonal Levi of \(\mathrm{SL}_2\), for the local factors of
Arthur, *A stable trace formula I. General expansions*, §3, (3.7).

`weylMatrix` acts by conjugation by the dual Weyl matrix. This matrix
belongs to the ambient dual group, so conjugation preserves the group.
On the fixed centre the conjugation sends the parameter \(t\) to
\(t^{-1}\). The lower weight on the image is thus the original upper
weight. These identifications give `weylWeights`.

`twistAt` evaluates the unitary norm power at a local uniformizer. Its
complex value is \(q_v^{-ix}\), since the uniformizer has absolute value
\(q_v^{-1}\). For the upper weight this is the twist at root coordinate
\(2x\) and scale \(1/2\). For the lower weight the character inverts the
value, corresponding to the coordinate \(-2x\) with the same scale.

If the two twisted classes at a good place are related by reflection,
injectivity of `parameter` identifies the two twisted uniformizer
values as inverses. `weyl_intertwines` applies the matrix conjugation
identity to the products of the chosen lifts with the central twists.
It gives `Satake.Intertwines` for the upper and lower actions at that
place and uses no unitarity hypothesis on the original Hecke characters.
