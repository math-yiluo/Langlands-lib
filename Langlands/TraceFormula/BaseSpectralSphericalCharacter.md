# Spherical characters on the corners of the base finite scheme groups

The cyclic trace comparison computes the local traces at a finite place `p` of a number
field `K` on the scheme points `PlaceGroupPoints K (cyclicBaseGroup K (r + 1)) (.inr p)` of
`GL_(r+1)`, with the Haar measure `baseSpectralFiniteHaar K (r + 1) p` and the compact open
subgroup `baseSpectralIntegralSubgroup K (r + 1) p`
(`Langlands/TraceFormula/CyclicFiniteSpectralData.lean`). The measure is the pushforward of
`finiteIntegralHaar K (r + 1) p` (`Langlands/TraceFormula/CyclicTraceLocalHaar.lean`) along
the inverse of the scheme coordinates
`localMatrixHomeomorph K (r + 1) p : PlaceGroupPoints K (cyclicBaseGroup K (r + 1)) (.inr p) ≃ₜ* GL_(r+1)(K_p)`
(`Langlands/TraceFormula/GeneralLinearLocalOrbitalTransport.lean`), and the subgroup is the
preimage under these coordinates of the integral matrices with integral inverse, the local
integral subgroup `FiniteAdelicGL.localIntegral K (r + 1) p`. This
module reads the spherical Hecke algebra `SphericalHeckeAlgebra (CompletionPadic.padicField p) r`
of the completion on that corner and proves that an irreducible admissible unitarizable
representation with a nonzero fixed vector has a character of this algebra computing its
ordinary character on spherical tests. This is the classical fact that the spherical Hecke
algebra is commutative, so that it acts on the (then one-dimensional) space of fixed vectors
of an irreducible admissible representation by a character.

Throughout, the scheme points carry their Borel σ-algebra.

## General lemmas

- `isInvInvariant_map_mulEquiv`: the pushforward of an inversion-invariant measure along a
  measurable group isomorphism is inversion invariant.
- `isometricInvariantPositiveForm σ hσ`: for a homomorphism `σ` from a group to the bounded
  operators of a complex inner product space `E` with `‖σ g x‖ = ‖x‖` for all `g` and `x`,
  the inner product of `E` is an invariant positive form of the algebraic representation
  `IsotypicTrace.toRepresentation σ`.
- `isUnitarizable_of_isometric_occurrence`: with `σ` as above, an irreducible representation
  `ρ` with a nonzero linear map `j : V → E` satisfying `j (ρ g x) = σ g (j x)` is
  unitarizable. The map `j` is injective (`IsotypicTrace.injective_of_isIrreducible`), and
  the inner product of `E` pulls back along it (`InvariantPositiveForm.comap`).
- `isInvInvariant_of_sphericalCoordinates P r ν U hτ hUS hν`: for a `p`-adic field `P`, a
  group topology on `GL_(r+1)(P)` equal to the canonical one
  (`P.canonicalGeneralLinearTopology (r + 1)`), locally compact and second countable, with a
  Borel σ-algebra, a Haar measure `ν` and an open subgroup `U` whose underlying subgroup is
  the spherical subgroup `Correspondence.sphericalSubgroup P r`, the condition `ν U = 1`
  implies that `ν` is inversion invariant. After substituting the topology, the σ-algebra and
  `U`, the identity map is measure preserving from `ν` to `sphericalHaar P r` by
  `measurePreserving_of_volume_one` (`Langlands/Representation/Hecke/CornerCoordinateTransport.lean`),
  so `ν = sphericalHaar P r`, which is inversion invariant by `sphericalHaar_isInvInvariant`
  (`Langlands/BaseChange/UnramifiedBaseChangeAdjoint.lean`).

## The base corner

For a number field `K`, `r : ℕ` and a finite place `p` of `K`:

- `isCompact_baseSpectralIntegralSubgroup`: the subgroup `baseSpectralIntegralSubgroup K (r + 1) p`
  is compact, as the preimage of the compact `FiniteAdelicGL.localIntegral K (r + 1) p` under a
  homeomorphism (`FiniteAdelicGL.isCompact_localIntegral`).
- `baseSpectralFiniteHaar_measurePreserving`: the scheme coordinates are measure preserving
  from `baseSpectralFiniteHaar K (r + 1) p` to `finiteIntegralHaar K (r + 1) p`.
- `finiteIntegralHaar_isInvInvariant` and `baseSpectralFiniteHaar_isInvInvariant`: both
  measures are inversion invariant. The first is `isInvInvariant_of_sphericalCoordinates` at
  `CompletionPadic.padicField p`, with the published comparisons
  `FiniteAdelicGL.localGL_topology_eq`, `FiniteAdelicGL.localIntegral_eq_sphericalSubgroup`
  and `finiteIntegralHaar_self`; the second follows by `isInvInvariant_map_mulEquiv`.
- `baseSpectralSphericalCorner K r p`: the equivalence of complex algebras from
  `SphericalHeckeAlgebra (CompletionPadic.padicField p) r` to the Hecke corner
  `HeckeAlgebra.Corner (baseSpectralFiniteHaar K (r + 1) p) (baseSpectralIntegralSubgroup K (r + 1) p) _`.
  It is the composite of a choice of the equivalence of
  `exists_sphericalCornerBaseCoordinates K p r`
  (`Langlands/TraceFormula/SphericalCornerCompletionCoordinates.lean`), from the spherical
  Hecke algebra to the corner of `GL_(r+1)(K_p)` for `finiteIntegralHaar` and
  `FiniteAdelicGL.localIntegral`, with `cornerCoordinateEquiv` for the scheme coordinates
  (`Langlands/Representation/Hecke/CornerCoordinateTransport.lean`). It satisfies
  - `baseSpectralSphericalCorner_apply`: `baseSpectralSphericalCorner K r p h x = h (localMatrixHomeomorph K (r + 1) p x)`;
  - `baseSpectralSphericalCorner_star`: it commutes with the stars;
  - `integral_norm_baseSpectralSphericalCorner`: the integral of `‖baseSpectralSphericalCorner K r p h‖`
    against `baseSpectralFiniteHaar K (r + 1) p` equals the integral of `‖h‖` against
    `sphericalHaar (CompletionPadic.padicField p) r`.
- `baseSpectralSphericalCorner_mul_comm`: the corner is commutative, transported from
  `sphericalHeckeAlgebra_mul_comm` (`Langlands/Representation/Unramified/SphericalHeckeCommutativity.lean`).
- `baseSpectralSphericalTest K r p h`: the Schwartz–Bruhat function on the scheme points
  underlying `baseSpectralSphericalCorner K r p h`; by `baseSpectralSphericalTest_apply` its
  value at `x` is `h (localMatrixHomeomorph K (r + 1) p x)`. By
  `baseSpectralSphericalTest_eq_baseSpectralFiniteTest` it equals
  `baseSpectralFiniteTest K (r + 1) p (finiteSphericalTest p r h)`, the pullback to the scheme
  points (`Langlands/TraceFormula/CyclicRestrictedSpectralTest.lean`) of the spherical test of
  the completion (`Langlands/TraceFormula/LocalUnramifiedSphericalTests.lean`).

## Characters

Let `ρ` be an admissible complex representation of the scheme points at `p` (on a space in
any universe), with admissibility witness `hρ`.

`distribution_baseSpectralSphericalTest_eq_zero`: if `ρ` has no nonzero vector fixed by
`baseSpectralIntegralSubgroup K (r + 1) p`, then
`Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ (baseSpectralSphericalTest K r p h) = 0`
for every `h`. The integrated action of a bi-invariant test has range in the fixed vectors
(`Hecke.integratedAction_range_le_fixedVectors`), so it is zero.

`BaseSpectralSphericalCharacterStatement K r p ρ hρ` states: if `ρ` is irreducible and
unitarizable and has a nonzero vector fixed by `baseSpectralIntegralSubgroup K (r + 1) p`,
then there is a homomorphism of complex algebras
`χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ` with, for every `h`,

- `Character.distribution (baseSpectralFiniteHaar K (r + 1) p) ρ hρ (baseSpectralSphericalTest K r p h) = χ h`,
- `‖χ h‖ ≤ ∫ ‖h g‖ d(sphericalHaar (CompletionPadic.padicField p) r)`,
- `χ (star h) = conj (χ h)`.

`baseSpectralSphericalCharacter` proves it. The published `sphericalCornerCharacter`
(`Langlands/BaseChange/SphericalCornerCharacter.lean`), applied to the commutative corner of
`baseSpectralFiniteHaar` and `baseSpectralIntegralSubgroup`, with the given invariant positive
form, gives a character `χ₀` of the corner computing the ordinary character on its tests,
bounded by the `L¹` norm of the test for `baseSpectralFiniteHaar`, and, for the
inversion-invariant measure `baseSpectralFiniteHaar`, sending the corner element whose test is
the adjoint of a test `f` to `conj (χ₀ f)`. Then `χ` is `χ₀` composed with
`baseSpectralSphericalCorner K r p`: the bound becomes the bound against `sphericalHaar` by
`integral_norm_baseSpectralSphericalCorner`, and the corner element of the adjoint of the
test of `h` is `baseSpectralSphericalCorner K r p (star h)` by
`baseSpectralSphericalCorner_star` and injectivity of the passage from corner elements to
tests.

## Local factors of cuspidal trace factorizations

`RestrictedCuspidalTraceFactors.isUnitarizable C p`: for a cuspidal trace factorization `C`
(`RestrictedCuspidalTraceFactors`, `Langlands/TraceFormula/RestrictedCuspidalTraceFactors.lean`)
and a finite place `p`, the local factor `C.ρ p` is unitarizable. Its local occurrence is a
nonzero linear map into the cuspidal `L²` space intertwining `C.ρ p` with the right
translation action through `ofPlace`, which is by norm-preserving operators
(`norm_fullAEL2CuspidalBoundedRightAction`), so `isUnitarizable_of_isometric_occurrence`
applies with the irreducibility of `C.ρ p`.
