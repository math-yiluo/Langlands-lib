# Auxiliary tests and rational Levi coordinates

`auxiliaryTests` proves [AuxiliaryTestsStatement](AuxiliaryTests.md) by
combining `auxiliaryLocallyConstant`, [auxiliarySmooth](AuxiliarySmoothProof.md)
and `auxiliaryRational`. For the first two results the support condition is a
compact bound on the projection of the nonzero locus of the test. Central equivariance
enters when constructing the map between test spaces.

## A common neighborhood for all integration parameters

Write \(q=(u,k)\) and let \(F(y,q)\) be the value of the upstairs test at
\(j(y)\sigma(u)\) conjugated through a lift of \(k\). By
`AuxiliaryChart.project_argument` the projection of this argument is
\(k^{-1}j_P(\pi_Y y)u k\), where \(j_P\) is the downstairs inclusion.
Apply `LeviChart.compact_bounds` to the compact set containing the
projected nonzero locus. It gives a compact set \(U_0\) such that for
every \(y\), \(F(y,q)=0\) off \(W=U_0\times K\).

Fix \(y\). For each \(q\in W\), both \(F(y',q')\) and \(F(y,q')\) equal
\(F(y,q)\) near \((y,q)\) by local constancy of the test and continuity
of the argument. Compactness of \(W\) gives one neighborhood of \(y\)
on which \(F(y',q)=F(y,q)\) for all \(q\in W\) simultaneously. Outside
\(W\) both sides vanish. Thus the entire function of \(q\) is locally
constant in \(y\). Applying the fixed integral with weight \(\chi_0(k)\)
and multiplying by the locally constant \(\sqrt{\delta_P(\pi_Y y)}\)
proves `auxiliaryLocallyConstant`. This argument places no local constancy
condition on the ambient character.

## Rational charts

Over a characteristic zero nonarchimedean local field, take the compatible
Levi data `L` and stable data `S`, `T` in the statement. Apply
`LeviChart.ofParabolic` to `L.down.chart` and its Iwasawa identity for
`S.dg`, `T.dg`. The lemmas `ofParabolic_local`, `ofParabolic_eq` and
`ofParabolic_measure` supply the locally constant modulus, recover the
original chart with its two Haar factors and verify the product measure.

`rationalAuxiliaryChart` uses `L.up.chart.i` and `L.up.chart.j` upstairs.
The actions in `S` and `T` give open surjections `E.project` and
`B.project`. The chosen central group is the group of rational points of
`B.C`. By `chart_i_includeCenter`, its inclusion into the ambient group
factors through the map on points of `L.center` and `E.includeCenter`.
The inverse isomorphism supplies a preimage of each point of `E.C`.
Hence this inclusion has image exactly the kernel of `E.project`, and
centrality and triviality of twisted conjugation follow from those of the
ambient center. On the Levi side two points \(y,y'\) have the same image
precisely when \(y'y^{-1}\) belongs to the image of `B.includeCenter`.
The right action commutes with projection by `Auxiliary.project_right`.
The radical lift is `L.radical` followed by inclusion, with projection
identity `L.sectionU`.

## The map for each ambient character

Fix any continuous \(\chi_0\) on the ambient group downstairs. For a test
\(f\) in `E.testSpace S.χ`, define \(D_{\chi_0} f\) pointwise by the
[auxiliary constant term](Auxiliary.md) with this weight. Local constancy
follows from the first part. For a Levi central point \(a\), `SameCharacter`
identifies `T.χ a` with `S.χ` on the corresponding ambient central point.
The input transformation law and `auxiliaryCentral` therefore give
\[
 (D_{\chi_0}f)(B.\mathrm{includeCenter}(a)y)
   = T.\chi(a)^{-1}(D_{\chi_0}f)(y).
\]
By `auxiliaryCompact` a compact set meets every contributing central orbit.
Its image under `B.project` contains the projection of every point where
\(D_{\chi_0}f\) is nonzero. This gives the last condition for membership
in `B.testSpace T.χ`.

`auxiliaryCompact` also gives the integrability needed to add two such
integrals. Pulling scalars out of the integral proves homogeneity, and
evaluation at each \(f,y\) determines the map uniquely. This proves
`rationalAuxiliaryMap`. Finally `auxiliaryRational` applies
`auxiliaryComparison` with the recovered chart, its original Haar factors
and the specified projections and lift. At \(\chi_0=1\) the resulting
value is `L.constant S f y` for every test and every Levi point.
