# Point calculations for the two simply connected covers

These are two consequences of the group schemes in `TransporterInputs`
for the connected enlargement in Labesse, *Stable twisted trace formula,
elliptic terms*, §IV.2, pp. 513–514. Write \(B=\overline F\otimes_F
\mathbb A_F\) for the geometric adeles.

## Inverse image on the stable cover

`enlargementStablePreimage` proves `EnlargementStablePreimageStatement`.
Suppose \(g\in C_I(B)\) maps to the image of \(t\in T_1(B)\) in the
enlargement. By `Enlargement.stableCover_mem` this image lies in the
enlarged stable subgroup. Its intersection with \(T_1\) is the torus
\(S_1\) by `Enlargement.intersection`, so \(t\) comes from a point
\(s\in S_1(B)\). The ratio of the images of \(s\) and \(g\) is the
identity and hence centralizes the enlarged stable subgroup. The lemma
`Enlargement.mem_torus_of_stable_lift` from `CriterionStableLift` now
places \(g\) in the image of \(S_{\mathrm{sc}}(B)\).

## Factorization on the ambient cover

`geometricCoverFactorization` proves `GeometricCoverFactorizationStatement`.
For a point of \(G^*(\overline F)\), use
`IsConnectedReductive.exists_central_mul_derived` to write the point as
a central element times an element of the derived group. The covering
isogeny \(C_G\to G^*_{\mathrm{der}}\) is finite and surjective. Thus
`affinePointsTarget_surjective_of_isAlgClosed` supplies a lift of the
second factor over \(\overline F\). Commuting the central factor to
the right gives the desired order.
