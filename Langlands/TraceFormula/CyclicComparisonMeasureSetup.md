# Scalar and Haar data for cyclic trace comparison

## Setting

Let `L/K` be a finite extension of number fields, `σ` a `K`-algebra
automorphism of `L`, and `r ≥ 0`. Write

* `G = cyclicBaseGroup K (r + 1)`, the group `GL_{r+1}` over `K`;
* `W = cyclicWeilGroup K L (r + 1)`, the Weil restriction of `GL_{r+1}`
  from `L` to `K`;
* `T = G_m` over `K`, with `iG : T → G` the scalar torus
  (`GeneralLinear.scalarTorus`) and `iW : T → W` the scalar torus of the
  Weil restriction (`weilScalarTorus K L r`);
* `τ = unitGaloisAut K L G σ`, the automorphism of `W` induced by `σ`, and
  `Θ = adelicAut K τ` the automorphism of `W(𝔸_K)` it induces;
* `Γ = positiveRationalSubgroup K W T iW`, and `mQ` the Haar measure
  `positiveRationalQuotientHaarMeasure K W T iW` on the quotient by `Γ`.

No hypothesis is made on `σ` beyond being a `K`-algebra automorphism of `L`;
in particular `L/K` need not be cyclic.

## Statement

`CyclicComparisonMeasureSetupStatement` asserts, for all such data:

1. `G` and `W` are connected reductive;
2. `iG` and `iW` are central;
3. the restrictions of rational characters along `iG` and `iW` are
   injective, with images of finite index;
4. `iW` is `iG` followed by the unit `G → W` of the Weil restriction
   (`AffineWeil.unit K L G`), and `τ` fixes `iW`;
5. the Haar measures on the norm-one subgroups of `G(𝔸_K)` and `W(𝔸_K)`
   are right invariant;
6. the Haar measures on `G(𝔸_K)` and `W(𝔸_K)` are invariant under
   inversion;
7. `Θ` preserves the Haar measure of `W(𝔸_K)`;
8. `Θ` preserves `Γ`, and the inverse of the automorphism it induces on the
   quotient by `Γ` preserves `mQ`.

The module also proves `adelicComplementaryHaar`: for an affine group
scheme `G` locally of finite type over a number field that is connected
reductive, and a Haar measure `mInf` on the infinite adelic group, there is
a right-invariant Haar measure `mFin` on the finite adelic group such that
the inverse of `AdelicGroupPoints.split` carries `mInf × mFin` to the Haar
measure `Measure.haar` of the adelic group.

## Proof

`cyclicComparisonMeasureSetup` proves the statement. Connected reductivity
of `G` is `isConnectedReductive_generalLinear`. `weilScalarSplitComponent`
gives connected reductivity of `W`, centrality of `iW`, injectivity and
finite index for its character restriction, and that every Galois
automorphism fixes `iW`. For `iG` these facts are `scalar_isCentral`,
`scalarCharacter_injective` and `scalarCharacter_finiteIndex` of
`WeilGeneralLinearCuspidalTransport`. The identity
`iW = iG ≫ AffineWeil.unit K L G` holds by definition.

Right invariance on the norm-one subgroups is `normOneHaarRightInvariant`.
The adelic groups are unimodular by `adelicHaarUnimodularity`, and a
right-invariant Haar measure is inversion invariant
(`isInvInvariant_of_isMulRightInvariant`). The automorphism `τ` has finite
order (`isOfFinOrder_unitGaloisAut`), so some positive iterate of `Θ` is the
identity (`adelicAut_isOfFinOrder_iterate`), and a topological automorphism
with that property preserves Haar measure
(`measurePreserving_of_iterate`). Item 8 is the first two conclusions of
`positiveQuotientTwistedTraceComparison`, applied to `iW`, `τ` and the
facts above.

`adelicComplementaryHaar` applies `productHaarNormalization` to the
topological group isomorphism `AdelicGroupPoints.split` and uses
unimodularity of the adelic group.

## Use

These are the central-character and measure data in the comparison of the
trace formula of `G` with the `σ`-twisted trace formula of `W`:
Arthur–Clozel (1989), Ch. 1, §§2 and 4, and Henniart–Lemaire (2011), II.6.
