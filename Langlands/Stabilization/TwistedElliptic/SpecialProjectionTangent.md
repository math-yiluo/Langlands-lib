# Tangent transport for special projections

`Enlargement.Inner.TangentRecovery` retains a Lie algebra isomorphism between the local stabilizer model and the rational stabilizer over a comparison field $E$, together with a single point $w$ of the stable ambient group over the dual numbers of $E$. Its equation says that conjugation by $w$ carries the geometrically transported model tangent points to the prescribed points of the rational stabilizer. This is the information in `GeometricTransport.recovery_differential` used for simultaneous comparison.

The internal proof of `Comparison.intertwining` deals with three sorts of tangent matrices.

* For the source representations, `intertwine_algebra` extends a geometric matching to a conjugation by a matrix $L$ over the dual numbers. Composing with the matrix of $w$ gives a matrix $T$ that intertwines the two source representations on corresponding tangent points. `conjugate_matrixUnit` and extraction of the infinitesimal coefficient give conjugation of tangent matrices by the reduction of $T$.
* On the common kernel, `transport_inclusion` applies base change naturality and the comparison equation for the kernel inclusions. Conjugation by $w$ fixes the transported kernel point because the original kernel is central. Consequently the same $T$ works on these dual number points, and `source_and_kernel` obtains both comparisons with one reduction of $T$.
* `geometric_points` expresses the geometric square of the projection on coefficient points. Thus the two representations pulled back from the target are intertwined on geometric points. `pulled_transport` applies `intertwine_tangent` to these representations and the same recovery equation. The rational square identifies the pullback restricted to the stabilizer with the representation pulled back along the rational projection.

Finally, the Lie base change equivalence identifies the recovered target Lie algebra with that of the base changed rational stabilizer. The transported equivalence and the two conjugating matrices give `TraceDensity.ProjectionIntertwining`.
