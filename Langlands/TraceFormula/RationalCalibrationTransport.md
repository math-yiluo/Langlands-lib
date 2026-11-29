# Transport of a calibrated orbital comparison at a rational pair

## Setting

Let `K` be a number field, `L` a field that is a finite-dimensional
`K`-algebra, `v₀` a finite place of `K` and `n` a natural number. Write
`A = K_{v₀}` (`FiniteCompletion K v₀`) and `B = K_{v₀} ⊗_K L`
(`LocalBaseChangeAlgebra K L (Sum.inr v₀)`), `G = cyclicBaseGroup K n` for
the general linear group scheme over `K` and `W = cyclicWeilGroup K L n` for
its Weil restriction, and `MG`, `MW` for their groups of points over `K_{v₀}`
(`PlaceGroupPoints`).

`RationalCalibrationTransportStatement K L v₀ n` quantifies over

* a `K`-algebra automorphism `σK` of `L`;
* a topological field `F`, a commutative topological `F`-algebra `E`, an
  `F`-algebra automorphism `σ` of `E` and a degree;
* ring isomorphisms `eF : A ≃ F` and `eE : B ≃ E`, continuous in both
  directions, such that `eE` carries the localized automorphism `id ⊗ σK`
  (`localGalois K L σK (Sum.inr v₀)`) to `σ`;
* `gamma ∈ GL_n(K)` and `delta ∈ GL_n(L)`, with images `xF ∈ GL_n(F)` and
  `xE ∈ GL_n(E)` obtained from the maps `K → A`, `L → B` followed by `eF`,
  `eE`;
* measures `μF` on `GL_n(F)` and `μE` on `GL_n(E)`, and two pairs of
  functions `testF j` on `GL_n(F)` and `testE j` on `GL_n(E)`, `j : Bool`.

Let `ordinary = ordinaryLocalModelCoordinates K n v₀ eF` and
`twisted = twistedLocalModelCoordinates K L n v₀ eE` be the identifications
`MG ≃ GL_n(F)` and `MW ≃ GL_n(E)`, `θG` the identity automorphism of `MG`
(`placeOne K G v₀`), `θW` the automorphism of `MW` induced by
`unitGaloisAut K L G σK`, and `yG`, `yW` the components at `v₀` of the
rational norm-one points defined by `gamma` and `delta`
(`normOneFinitePlaceProjection` of `rationalNormOne`).

## Statement

Assume

1. `ConcordAt σ degree μF μE (testE false) (testF false) xE xF`: the pair
   indexed by `false` is concordant at `(xE, xF)`;
2. the orbital comparison in the scheme-valued groups: for all Haar,
   right-invariant measures on the centralizer of `yG` in `MG` and on the
   `θW`-twisted centralizer of `yW` in `MW`, and all quotient measures
   compatible (`IsCompatible`) with them and with the transported measures
   `μF.map ordinary⁻¹`, `μE.map twisted⁻¹`, if the twisted orbital integral
   of `testE false ∘ twisted` at `yW` equals the orbital integral of
   `testF false ∘ ordinary` at `yG`, then the same equality holds for the
   pair indexed by `true`.

Then `ConcordAt σ degree μF μE (testE true) (testF true) xE xF`.

The second hypothesis is the private predicate `orbitalComparison` of the
module, stated with the two local points as explicit arguments.

## Proof

`rationalCalibrationTransport` proves the statement.
`rationalLocalModelCoordinates` shows that `θG` is the identity, that
`twisted` intertwines `θW` with the entrywise action of `σ`, and that
`ordinary⁻¹ xF = yG` and `twisted⁻¹ xE = yW`. After rewriting the two points
in hypothesis 2, `calibratedLocalConcordanceTransport` applies with the
inverse identifications as the transport maps.

## Sources

The comparison of the test at the place under study with a calibration pair
is Henniart–Lemaire (2011), I.6.8–I.6.9. The transport between the
scheme-valued local groups and the matrix groups over the supplied fields is
internal.
