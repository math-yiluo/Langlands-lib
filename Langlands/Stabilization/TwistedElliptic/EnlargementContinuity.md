# Galois continuity on the enlargement and its covers

Fix a number field \(F\), write \(B=\overline F\otimes_F\mathbb A_F\), and
let \(\Gamma=\operatorname{Gal}(\overline F/F)\) act on \(B\) through the
first tensor factor. We use the Krull topology on \(\Gamma\).

For a connected reductive group \(G/F\) and \(x\in G(B)\),
`isLocallyConstant_widePoints` proves that \(\sigma\mapsto\sigma(x)\) is
locally constant. Reductivity supplies affineness and smoothness, and smoothness
implies that the structure morphism is locally of finite type. Thus
`AdelicCoefficient.exists_open_fix` in `AdelicCoefficientProof` gives an open
subgroup \(H\) fixing \(x\). Indeed, the images of finitely many generators of
the coordinate algebra involve only finitely many elements of \(\overline F\).
The subgroup fixing those elements works. Now each \(\sigma H\) is an open
neighborhood on which the orbit map is constant, as expressed by
`AdelicCoefficient.isLocallyConstant_orbit`.

* `enlargementWideContinuity` proves `EnlargementWideContinuityStatement`.
  For an enlargement \(P\), both the enlarged group `P.H` and the connected
  stable group `P.I` are connected reductive by the fields `reductive` and
  `connected`. Apply the preceding result to these two groups. For `P.S`,
  use `AdelicCoefficient.isLocallyConstant_points` with the torus hypothesis
  `P.torusS`.
* `coverGaloisContinuity` proves `CoverGaloisContinuityStatement`. For a torus
  resolution \(R\), the maps in `R.coverI` and `R.coverG` exhibit `R.CI` and
  `R.CG` as simply connected covers. The source of each cover is semisimple
  and hence connected reductive. The same argument therefore gives local
  constancy for the two groups of geometric adelic points.
