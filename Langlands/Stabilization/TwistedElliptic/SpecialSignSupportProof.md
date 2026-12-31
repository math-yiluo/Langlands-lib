# Finite support of the signs of special endpoints

`specialSignSupport` proves `SpecialSignSupportStatement`. For each coset in the
special adelic space, the associated endpoint has finite-place sign $1$ outside
a finite set, which can depend on the coset. This supplies the support condition
for the product of signs in `specialOrbitalReduction`, motivated by the sign
weights in Labesse, *Stable twisted trace formula: elliptic terms* (2004),
§§V.2–V.3, pp. 524–526. The argument works without a rational prenorm and does
not require the endpoint to be regular.

1. Take a representative of the coset. The endpoint property of descent gives
   a transporter for the associated adelic point $\delta$. By
   `SpecialEndpoint.affineNeutral_fixed` the full twisted centralizer of
   $\delta$ over the adeles is smooth, and its relative identity component is
   affine. Take a smooth representative $N$ of that component with geometrically
   connected fibres.
2. For any field-valued projection of the adeles, `fiber_neutral` first pulls
   back the relative component. Over the field, its geometric connectedness
   identifies it with the ordinary identity component of the pulled-back full
   group. The comparison of full groups under base change and `fixed_field`
   identify this with `OrbitalSign.neutral` at the projected point.
3. `reductive_neutral` uses this argument at the geometric point over **every**
   point of the adelic spectrum. The corresponding ring map gives its target
   field an algebra structure over the number field, hence characteristic zero.
   The special point gives quasi-semisimplicity by `projected_quasiSemisimple`.
   `neutralReductive` now proves connected reductivity of the neutral group,
   in particular the pseudo-reductivity required on geometric fibres. Together
   with smoothness and affineness this proves reductivity of $N$.
4. `Adelic.eventually_isQuasiSplit` gives quasi-splitness of the fibres of $N$
   at almost all finite places. Use `fiber_neutral` at each of those completion
   maps. A quasi-split inner form exists for the local neutral group, and
   `kottwitzRankSign_of_quasiSplit` makes its rank sign $1$. With the projected
   quasi-semisimplicity this is the requested witness of `OrbitalSign.finite`.
