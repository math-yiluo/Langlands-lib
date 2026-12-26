# Commutation with the centre of the auxiliary group

The stable discrepancy in Labesse, *Stable twisted trace formula,
elliptic terms*, §IV.2, pp. 513–515, has a factor in \(Z(J_q)\).
Changing the stable lift in `CriterionNormalization` moves a torus
point past this factor. The needed commutation follows from the
central and neutral factorization of the stable centralizer and the
description of \(J_q\) in `Prenorm`.

`QuasiSplitChart.commute_I_of_centerJ` works on geometric points.
By `StableGroupTransport.stable_points_product`, a point of \(I_q\)
is a product of a central point and a point of the identity component
of the full centralizer. Every element of \(Z(J_q)\) commutes with
the first factor by centrality in the ambient group and with the
second because `connectedPoints` is contained in \(J_q\).

`StableModel.commute_diagonal_centerJ` extends this calculation to
geometric adeles. Over the algebraic closure, left and right
multiplication of the stable inclusion by the given constant point
agree on all rational points by `M.geometric` and the preceding lemma.
The source is smooth over the field, hence reduced and locally of
finite type. The target is affine, hence separated. Accordingly
`hom_ext_rationalPoints` identifies the two morphisms. Evaluating at
the geometric adelic point and applying the affine base change
equivalence gives the desired commutation with the diagonal element.

`Enlargement.commute_stableCover` now factors the stable cover through
the stable model and applies the map into the enlargement. The argument
does not require the stable model to be connected.
