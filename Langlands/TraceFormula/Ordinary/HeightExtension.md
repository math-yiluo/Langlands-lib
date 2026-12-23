# Extending norm-one tests in height coordinates

Fix a connected reductive group, real coordinates on its character dual,
and the ordinary datum `B` in these coordinates. `ordinaryDatum.coordinates`
is the homeomorphism

\[
 (n,x)\longmapsto n\,\mathrm{lift}(x)
\]

from the product of the norm-one group and the height space to the full
adelic group. The inverse takes the height of the argument and removes the
lift of that height by right multiplication. `height_mul_lift` and
`height_eq_zero_iff` show that the remaining group element has norm one.

For a Schwartz height profile \(b\) with \(b(0)=1\) and compactly supported
continuous norm-one test \(k\), `HeightProfile.extend` has value
\(k(n)b(x)\) in these coordinates. Its restriction is exactly \(k\).
It commutes with left translation by norm-one elements, including the
central translates used for projection. The extension is continuous and
has compact support when the profile does, for instance for `HeightProfile.bump`.

`integrable_extend` uses `ordinaryDatum.measurePreserving_mul_lift` to pass
integrability of the product to the fixed adelic Haar measure. On the
norm-one slice the normalized split test separates by construction.
`regular_extend` identifies the zero restriction under the pushforward of
`ordinaryDatum.fibreHaar` and applies `HeightProfile.regular` to prove
Fourier regularity. This construction extends the height variable only and
can be applied after extension by the outside unit and choice of central lift.
