# Spherical characters on the corners of the finite Weil scheme groups

Let `L/K` be a finite extension of number fields, `r : ℕ` and `p` a finite place of `K`. The
cyclic trace comparison computes the local traces of the scalar extension at `p` on the
scheme points `PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr p)` of the Weil
restriction of `GL_(r+1)`, with the Haar measure `weilSpectralFiniteHaar K L (r + 1) p` and the
compact open subgroup `weilSpectralIntegralSubgroup K L (r + 1) p`
(`Langlands/TraceFormula/CyclicFiniteSpectralData.lean`). The measure is the pushforward of
`finiteWeilProductHaar K L (r + 1) p` (`Langlands/TraceFormula/CyclicTraceLocalHaar.lean`)
along the inverse of the coordinates
`localPointsHomeomorph K L (r + 1) (.inr p)` with `GL_(r+1)(L ⊗_K K_p)`
(`Langlands/TraceFormula/GeneralLinearBaseChangeLocal.lean`), and `finiteWeilProductHaar` is
itself the pushforward of the product over the places `q` of `L` above `p` of the measures
`finiteIntegralHaar L (r + 1) q`, along the inverse of
`finiteTensorGLCoordinates K L p (r + 1) : GL_(r+1)(L ⊗_K K_p) ≃ₜ* ∀ q, GL_(r+1)(L_q)`
(`Langlands/TraceFormula/LocalTensorRationalDensity.lean`). The subgroup is the preimage of
the matrices over `localIntegers K L p` with inverse over the same ring.

This module reads, at each place `q` above `p`, the spherical Hecke algebra
`SphericalHeckeAlgebra (towerPadicField p q) r` of the completion `L_q`
(`towerPadicField`, `Langlands/Global/AdelicFunctoriality/UnramifiedUnitNorm.lean`) on the
corner of the scheme points, and proves that an irreducible admissible unitarizable
representation with a nonzero fixed vector has one character of each of these algebras,
computing its ordinary character, and its twisted character for every intertwiner with a
twist preserving the integral subgroup, on the tensor products of spherical functions. This
is the classical fact that the spherical Hecke algebra of a product of groups `GL_(r+1)(L_q)`
is commutative, so that it acts on the (then one-dimensional) space of fixed vectors of an
irreducible admissible representation by a character, which is a product of characters of
the factors.

Throughout, the groups `GL_(r+1)(L_q)` and the scheme points carry their Borel σ-algebras,
and `Q` denotes the finite type `FinitePlacesAbove L p` of places of `L` above `p`.

## Coordinates and measures

- `weilSpectralProductCoordinates K L r p`: the topological group isomorphism from the scheme
  points at `p` to `∀ q : Q, GL_(r+1)(L_q)`, the composite of
  `localPointsHomeomorph K L (r + 1) (.inr p)` and `finiteTensorGLCoordinates K L p (r + 1)`
  (`weilSpectralProductCoordinates_apply`).
- `isCompact_weilSpectralIntegralSubgroup`: the subgroup `weilSpectralIntegralSubgroup K L (r + 1) p`
  is compact (`isCompact_localIntegralSubgroup`).
- `unitGalois_placeAut_mem_weilSpectralIntegralSubgroup`: for `σ ∈ Gal(L/K)`, the automorphism
  `AdelicGroupAutomorphism.placeAut K (AdelicGroupAutomorphism.unitGaloisAut K L (cyclicBaseGroup K (r + 1)) σ) (.inr p)`
  of the scheme points at `p` maps a point into the integral subgroup exactly when the point
  lies in it; this is `unitGalois_placeAut_mem_localIntegralFamily` at the place `.inr p`
  (`Langlands/TraceFormula/AdelicAutFactors.lean`).
- `weilSpectralProductCoordinates_mem_iff`: a point lies in the integral subgroup exactly when
  its coordinates lie in the product `piOpenSubgroup` of the local integral subgroups
  `FiniteAdelicGL.localIntegral L (r + 1) q`, by `mem_integralSubgroup_localIntegers_iff`
  (`Langlands/TraceFormula/LocalIntegralProduct.lean`).
- `weilSpectralFiniteHaar_measurePreserving`: the coordinates are measure preserving from
  `weilSpectralFiniteHaar K L (r + 1) p` to `Measure.pi fun q => finiteIntegralHaar L (r + 1) q`,
  by the two pushforward descriptions above and `finiteWeilProductHaar_map`.
- `weilSpectralFiniteHaar_isInvInvariant`: `weilSpectralFiniteHaar K L (r + 1) p` is inversion
  invariant. It is the pushforward of the product measure along the inverse of the
  coordinates; the product measure is inversion invariant because each factor is
  (`finiteIntegralHaar_isInvInvariant`, `Langlands/TraceFormula/BaseSpectralSphericalCharacter.lean`),
  and `isInvInvariant_map_mulEquiv` of the same file transports inversion invariance along the
  measurable group isomorphism.

## The corners

- `weilSpectralTowerCorner K L r p q`: for `q : Q`, a choice of the equivalence of complex
  algebras of `exists_sphericalCornerTowerCoordinates p q r`
  (`Langlands/TraceFormula/SphericalCornerCompletionCoordinates.lean`), from
  `SphericalHeckeAlgebra (towerPadicField p q) r` to the Hecke corner of `GL_(r+1)(L_q)` for
  `finiteIntegralHaar L (r + 1) q` and `FiniteAdelicGL.localIntegral L (r + 1) q`. It keeps
  values (`weilSpectralTowerCorner_apply`), commutes with the stars
  (`weilSpectralTowerCorner_star`) and keeps the integral of the pointwise norm, against
  `sphericalHaar (towerPadicField p q) r` on the source side
  (`integral_norm_weilSpectralTowerCorner`). The corner of `GL_(r+1)(L_q)` is commutative
  (`weilSpectralTowerCorner_mul_comm`), transported from `sphericalHeckeAlgebra_mul_comm`
  (`Langlands/Representation/Unramified/SphericalHeckeCommutativity.lean`).
- `weilSpectralProductCorner K L r p`: the equivalence of complex algebras from the corner of
  `∀ q : Q, GL_(r+1)(L_q)` for the product measure and the product subgroup to the corner of the
  scheme points for `weilSpectralFiniteHaar` and `weilSpectralIntegralSubgroup`; it is
  `cornerCoordinateEquiv` (`Langlands/Representation/Hecke/CornerCoordinateTransport.lean`) for
  the coordinates, and keeps the integral of the pointwise norm
  (`integral_norm_weilSpectralProductCorner`).
- `weilSpectralCorner_mul_comm`: the corner of the scheme points is commutative. The corner of
  the product is commutative by `finiteProductCornerCommutative`
  (`Langlands/Representation/Hecke/FiniteProductCorner.lean`), because each factor corner is
  commutative and each local integral subgroup has mass one (`finiteIntegralHaar_self`).
- `weilSpectralSphericalCorner K L r p h`: for a family `h q ∈ SphericalHeckeAlgebra (towerPadicField p q) r`,
  the image under `weilSpectralProductCorner` of the product element `cornerPiTensor` of the
  elements `weilSpectralTowerCorner K L r p q (h q)`. Its value at `x` is
  `∏ q, h q (weilSpectralProductCoordinates K L r p x q)`
  (`weilSpectralSphericalCorner_apply`), and for the family of units it is the unit of the
  corner (`weilSpectralSphericalCorner_one`).
- `weilSpectralSphericalTest K L r p h`: the Schwartz–Bruhat function on the scheme points
  underlying `weilSpectralSphericalCorner K L r p h`, with the same values
  (`weilSpectralSphericalTest_apply`). By `weilSpectralSphericalTest_eq_weilSpectralFiniteTest`
  (under an instance `IsAffine (cyclicWeilGroup K L (r + 1)).X.left`) it equals
  `weilSpectralFiniteTest K L r p` (`Langlands/TraceFormula/CyclicRestrictedSpectralTest.lean`)
  of the pullback along `finiteTensorGLCoordinates K L p (r + 1)` of
  `SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)`, the tensor product of
  the spherical tests of the completions
  (`Langlands/TraceFormula/LocalUnramifiedSphericalTests.lean`).

## Characters

Let `ρ` be an admissible complex representation of the scheme points at `p` (on a space in
any universe), with admissibility witness `hρ`, and write `μE` for
`weilSpectralFiniteHaar K L (r + 1) p` and `UE` for `weilSpectralIntegralSubgroup K L (r + 1) p`.

`twistedDistribution_weilSpectralSphericalTest_eq_zero` and
`distribution_weilSpectralSphericalTest_eq_zero`: if `ρ` has no nonzero vector fixed by `UE`,
then for every operator `A` on the space of `ρ` and every family `h`, the twisted character
`twistedDistribution μE ρ hρ A` and the character `Character.distribution μE ρ hρ` vanish at
`weilSpectralSphericalTest K L r p h`. The integrated action of a bi-invariant test has range
in the fixed vectors (`Hecke.integratedAction_range_le_fixedVectors`), so it is zero.

`WeilSpectralSphericalCharacterStatement K L r p ρ hρ` states: if `ρ` is irreducible and
unitarizable and has a nonzero vector fixed by `UE`, then there are homomorphisms of complex
algebras `χ q : SphericalHeckeAlgebra (towerPadicField p q) r →ₐ[ℂ] ℂ`, one for each `q : Q`,
with

- `Character.distribution μE ρ hρ (weilSpectralSphericalTest K L r p h) = ∏ q, χ q (h q)` for
  every family `h`;
- `‖χ q h‖ ≤ ∫ ‖h g‖ d(sphericalHaar (towerPadicField p q) r)` and
  `χ q (star h) = conj (χ q h)` for every `q` and `h`;
- for every group automorphism `α` of the scheme points with `α g ∈ UE ↔ g ∈ UE` for all `g`,
  and every equivalence `A` of representations from `ρ` to `ρ ∘ α`, writing `1` for the
  family of units, the twisted character `twistedDistribution μE ρ hρ A` of
  `weilSpectralSphericalTest K L r p 1` is nonzero, and its value at
  `weilSpectralSphericalTest K L r p h` is its value at `weilSpectralSphericalTest K L r p 1`
  times `∏ q, χ q (h q)`, for every family `h`.

`weilSpectralSphericalCharacter` proves it. The published `sphericalCornerCharacter`
(`Langlands/BaseChange/SphericalCornerCharacter.lean`), applied to the commutative corner of
`μE` and `UE` with an invariant positive form of `ρ`, gives a character `χ₀` of the corner
computing the ordinary character on its tests, bounded by the `L¹` norm of the test for `μE`,
sending the corner element whose test is the adjoint of a test `f` to `conj (χ₀ f)` (for the
inversion-invariant measure `μE`), and, for `α` and `A` as above, with a nonzero twisted
character at the unit and twisted character `χ₀ f` times that value at the test of `f`. Then
`χ q` is `χ₀` composed with the embedding of `SphericalHeckeAlgebra (towerPadicField p q) r`
through `weilSpectralTowerCorner`, the coordinate insertion `cornerPiCoordinate` (units at
the other places) and `weilSpectralProductCorner`:

- the product formula is `algHom_cornerPiTensor` (`Langlands/Representation/Hecke/FiniteProductCorner.lean`);
- the bound becomes the bound against `sphericalHaar` by
  `integral_norm_weilSpectralProductCorner`, `integral_norm_cornerPiCoordinate` and
  `integral_norm_weilSpectralTowerCorner`;
- the embedding commutes with the stars (`weilSpectralTowerCorner_star`,
  `cornerPiCoordinate_star`, `cornerCoordinateEquiv_star`), and the passage from corner
  elements to tests is injective, which gives the star relation;
- the twisted relations are those of `χ₀` at `weilSpectralSphericalCorner K L r p h`, with
  `weilSpectralSphericalCorner_one` for the unit.
