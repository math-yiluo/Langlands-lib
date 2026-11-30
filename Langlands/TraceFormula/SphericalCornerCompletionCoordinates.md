# The spherical Hecke algebra in the coordinates of a completion

The Library's spherical Hecke algebra `SphericalHeckeAlgebra P r`
(`Langlands/Representation/Unramified/HeckeOperators.lean`) is the Hecke corner of
`GL_(r+1)` over a `p`-adic field `P`, formed with the canonical matrix topology
`P.canonicalGeneralLinearTopology (r + 1)`, its Borel σ-algebra, the spherical subgroup
`sphericalOpenSubgroup P r` (the matrices with integral entries and integral inverse) and
the Haar measure `sphericalHaar P r` giving that subgroup mass one. A finite completion
`K_v` of a number field carries its own completion topology, and the trace comparisons of
the Library form their corners there, with the local integral subgroup
`FiniteAdelicGL.localIntegral` and the Haar measure `finiteIntegralHaar`
(`Langlands/TraceFormula/CyclicTraceLocalHaar.lean`). This module identifies the two
corners, so that a character of the spherical Hecke algebra can be read on the corner in
which a trace is computed, and conversely.

## General statement

`SphericalCornerCompletionCoordinatesStatement P r μ U hU` concerns an arbitrary group
topology `τ` on `GL_(r+1)(P)`, a Borel σ-algebra for it, a Haar measure `μ` and a compact
open subgroup `U`. It states: if `τ` equals the canonical matrix topology, `U` (as a
subgroup) is the spherical subgroup `Correspondence.sphericalSubgroup P r`, and `μ U = 1`,
then there is an equivalence of complex algebras
`e : SphericalHeckeAlgebra P r ≃ₐ[ℂ] HeckeAlgebra.Corner μ U hU` with

- `e f x = f x` for every `f` and every `x` (the same function),
- `e (star f) = star (e f)`, where the star of a corner is
  `(star f) x = conj (f x⁻¹)`,
- `∫ ‖e f x‖ dμ = ∫ ‖f y‖ d(sphericalHaar P r)`.

`sphericalCornerCompletionCoordinates` proves it when the group is moreover locally
compact and second countable for `τ`. After substituting the topology, the Borel
σ-algebra is the canonical one (`BorelSpace.measurable_eq`) and `U` is
`sphericalOpenSubgroup P r` (an open subgroup is determined by its underlying subgroup).
The identity map is then a topological group equivalence carrying the spherical subgroup
to itself, and both measures give it mass one, so the published
`measurePreserving_of_volume_one` (`Langlands/Representation/Hecke/CornerCoordinateTransport.lean`)
shows that it is measure preserving from `μ` to `sphericalHaar P r`; hence
`μ = sphericalHaar P r`. The two corners are then the same algebra and `e` is the identity.

## Base field

For a number field `K` and a finite place `v`, `exists_sphericalCornerBaseCoordinates K v r`
gives such an equivalence from `SphericalHeckeAlgebra (CompletionPadic.padicField v) r`
to the corner of `GL_(r+1)(K_v)`, with the completion topology, for
`finiteIntegralHaar K (r + 1) v` and `FiniteAdelicGL.localIntegral K (r + 1) v`, with the
same three properties (the integral on the left now against `finiteIntegralHaar`). The
hypotheses of the general statement are the published comparisons
`FiniteAdelicGL.localGL_topology_eq` (the completion matrix topology is the canonical
one), `FiniteAdelicGL.localIntegral_eq_sphericalSubgroup` (the local integral subgroup
is the spherical subgroup) and `finiteIntegralHaar_self` (mass one). Local compactness
and second countability come from the nonarchimedean local field structure of the
completion (`Global.FiniteCompletion.isNonarchimedeanLocalField`,
`LocalFieldTopology.generalLinear_locallyCompactSpace`,
`LocalFieldTopology.generalLinear_secondCountableTopology`).

## Places of an extension

For number fields `K` and `L` (in one universe) with `L` a `K`-algebra, a finite place `p`
of `K` and a finite place `q` of `L` lying over `p`, the completion `L_q` is a finite
extension of `ℚ_p` through `K_p`; the Library's `towerPadicField p q`
(`Langlands/Global/AdelicFunctoriality/UnramifiedUnitNorm.lean`) is this `p`-adic field.
The module proves

- `mem_towerIntegers_iff_adicCompletionIntegers`: the integers of the canonical
  realization of `towerPadicField p q` are the completed integers of `L_q`, from the
  equivalence of the completion valuation and the canonical valuation
  (`tower_valued_isEquiv`);
- `towerGL_topology_eq`: the matrix topology of `GL_n(L_q)` from the completion topology
  is `(towerPadicField p q).canonicalGeneralLinearTopology n`, from `tower_topology_eq`;
- `localIntegral_eq_towerSphericalSubgroup`: `FiniteAdelicGL.localIntegral L (r + 1) q`
  has the spherical subgroup of `towerPadicField p q` as its underlying subgroup;

and `exists_sphericalCornerTowerCoordinates p q r`, the equivalence from
`SphericalHeckeAlgebra (towerPadicField p q) r` to the corner of `GL_(r+1)(L_q)` for
`finiteIntegralHaar L (r + 1) q` and `FiniteAdelicGL.localIntegral L (r + 1) q`, with the
same three properties.
