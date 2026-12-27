# Local lifts to the tori of the simply connected covers

`enlargementToralLift` proves `EnlargementToralLiftStatement` of
`TransporterInputs`. The result supplies local lifts for the two torus
factors of the transporter in Labesse, *Stable twisted trace formula,
elliptic terms*, §IV.2, pp. 513–514. The proof first treats general
points over test schemes and then specializes to the spectrum of the
geometric adeles. All the covers used below are flat, surjective and
locally of finite presentation.

## Local decomposition

For a connected reductive group \(G\) over a field, `local_central_derived`
lifts points locally to the simply connected cover \(C\) of its derived
group modulo the centre of \(G\). As in `CommutatorCoverImage`, choose
a central torus \(B\) such that multiplication from \(B\times G_{\rm der}\)
is surjective. Surjectivity persists for \(B\times C\to G\) by base change
and composition. This multiplication is flat by
`subgroupMultiplication_flat_of_surjective` and locally of finite
presentation by finite type over the field and local Noetherianity of
\(G\). Pull it back along the given point. The second projection gives
the required lift and the first accounts for the central discrepancy.

Write \(Z\) for the added torus, \(M\) for the stable model and \(I'\)
for the enlarged stable group in \(H\). To obtain `local_stable_factors`,
consider any closed subgroup of \(H\) containing the images of \(Z\) and
\(M^\circ\). Its inverse image in the original group contains \(M^\circ\)
and, by `overlap`, the twisted centre. Thus it contains \(M\) by
`StableModel.range_le_of_isClosedSubgroup`. A point of \(I'\) locally
splits as \(zj(g)\) by `local_factors`. Removing \(z\) shows that \(g\)
belongs to \(M\) by `restrict`. Membership in the chosen closed subgroup
then descends to the original test scheme.

Apply this argument to the schematic image of multiplication from
\(Z\times M^\circ\) to \(H\). The map is a homomorphism since \(Z\) is
central. The product is connected reductive, hence smooth and
geometrically integral. The projection to the schematic image is a
cover by `HomImage`. Pullback gives a factorization using \(M^\circ\).
Consequently a central point of \(M^\circ\) centralizes all of \(I'\)
after mapping to \(H\), as the commutation identity can be checked on
these local products.

## Restriction to the tori

Compose the local factorizations with the cover of `local_central_derived`.
On the stable side the two central factors just described centralize
\(I'\). On the ambient side the image of the original centre lies in the
centre of \(H\) by `centralizer_of_comap` applied to the whole group.

For a stable torus point, `mem_torus_of_stable_lift` now puts the
lift in the torus of the stable cover. For an ambient torus point,
`mem_torus_of_ambient_lift` in `CriterionPrescribed` uses the centralizer
of the image of the torus to put the lift in the torus of the ambient
cover. Both conclusions hold on the respective composite covers.
