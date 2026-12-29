# Parameter measures at number-field places

`TraceDensity.ChartField K mult` collects the field properties used
for comparing trace densities. The field must be proper and either
ultrametric or a finite dimensional real normed space. On every
coordinate space \(K^d\), Borel additive Haar measure must scale on
balls under linear automorphisms \(L\) by
\(\|\det_K L\|^{\mathrm{mult}}\).

`ChartField.infinitePlace` and `ChartField.finitePlace` verify these
conditions with the normed fields and exponents in `RatioAt`. For an
infinite place \(w\), the real normed space structure comes from
`Global.exists_normedSpace_real_infiniteCompletion`. For a finite
place the valued field has ultrametric distance and local compactness
gives properness.

In both cases use
`Global.LocalModularCharacter.measure_image_eq_addEquivAddHaarChar_mul`
to compute the image measure of the ball. The additive automorphism
is the continuous additive equivalence underlying \(L\).
`Global.addEquivAddHaarChar_placeLinear_eq_placeNorm` identifies its
factor with the normalized place norm of the determinant. Taking real
values gives the formula with `w.mult` at an infinite place and
exponent one at a finite place.

`ChartField.control` and `ChartField.expansion` apply the respective
metric estimates of `TraceDensityStrictProduct` and `TraceDensityExpansion`
on these coordinate spaces. They give ball control for strict coordinate
products and small ball expansion for maps tangent to the identity.
