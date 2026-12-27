# Geometric discrepancy of a product transporter

In the proof of Theorem IV.2.2 of Labesse, *Stable twisted trace formula,
elliptic terms* (2004), pp. 513–515, a geometric factor and an adelic
factor yield the desired rational point. `Enlargement.HasProductTransporter`
records the existence of such a representative in the coordinates of
`CriterionTransporter`. For \(B=\overline F\otimes_F\mathbb A_F\), it
requires \(x_0\in G^*(\overline F)\) and \(y\in G(\mathbb A_F)\) such that

\[
x=j\bigl(\Delta(x_0)\psi_B(\operatorname{ext}y)^{-1}\bigr)
\]

is a transporter for \(\delta\) and \(q\). The inverse corresponds to
the twisted conjugate \(y^{-1}\delta\theta(y)\). This definition uses
both equations in `IsTransporter`, including the local constancy
conditions on the discrepancy factors.

## Reflecting stable membership

`mem_I_of_widePoint` proves that \(j(\Delta c)\in I_1(B)\) implies
\(c\in I_q\) for \(c\in G^*(\overline F)\). The restriction property of
the enlargement puts \(\Delta c\) in the image of the stable model over
\(B\). Choose a prime of \(B\), which is nonzero by the injectivity of
the left tensor inclusion. Its image in \(\operatorname{Spec}\overline F\)
is the unique point. The composite into \(G^*\) therefore places the
underlying point of \(c\) in the image of the stable model. The closed
immersion of this model is surjective on stalks, so
`TorsionDetermination.exists_lift_of_mem_range` lifts \(c\) as an
\(\overline F\)-point. The defining base change identity of `StableModel`
identifies the result with membership in \(I_q\). The argument works
also for a disconnected stable model.

## Obtaining the geometric factors

By the Galois formula for \(\psi_B(\operatorname{ext} y)\),
`discrepancy_prenormTransporter` identifies the discrepancy of \(x\)
with the image of \(a_\sigma=x_0u_\sigma\sigma(x_0)^{-1}\).
Keep the transporter’s central factor \(b_\sigma\in Z(J_q)\).
The image of \(c_\sigma=b_\sigma^{-1}a_\sigma\) belongs to \(I_1(B)\),
so the preceding reflection puts \(c_\sigma\) in \(I_q\). This gives
`geometric_discrepancy_of_product` with both factors locally constant.
`hasProductTransporter_iff` thus recovers the full output of
`TrivialObstructionTransporterStatement`.

`QuasiSplitChart.stable_le_J_of_pair` proves \(I_q\le J_q\) when the
point preserves a Borel pair. By `StableGroupTransport.stable_points_product`
each element is a product of a central point and a point of the neutral
component of the full centralizer. The latter belongs to \(J_q\) by
definition. The former centralizes the maximal torus of the preserved
pair and therefore lies in that torus by `maximalTorusCentralizer`.
Together with the geometric factors, this allows
`hasGlobalPrenorm_of_product` to apply the rationality argument of
`CriterionRational` for any special \(q\).

Finally, `trivialObstructionTransporter_iff_product` combines the
equivalence for the output with `CriterionNormalization` for the input.
The globalization assertion is equivalent to producing a product
transporter from a factorization with `HasDiagonalDefects` relative to
the original ambient class. This equivalence leaves the arithmetic
existence of that transporter as a separate assertion.
