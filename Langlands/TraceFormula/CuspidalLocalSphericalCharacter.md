# The spherical character of a cuspidal local component at a good place

Module `Langlands.TraceFormula.CuspidalLocalSphericalCharacter`, namespace
`Langlands.TraceFormula`. It defines the predicate `HasSphericalScalar`, states
`CuspidalLocalSphericalCharacterStatement.{u, uW}` and
`CuspidalTowerSphericalCharacterStatement.{u, uW}`, and proves them as
`cuspidalLocalSphericalCharacter` and `cuspidalTowerSphericalCharacter`.

## The predicate `HasSphericalScalar`

Let `G` be a topological group, `ρ` a complex representation of `G` on a space `V`, `J` a
subset of `G`, `h : G → ℂ` a function and `c` a complex number. The structure
`HasSphericalScalar ρ J h c` is a proposition with one field, `scaling`. It says: whenever
`G` is Hausdorff, locally compact and totally disconnected and carries its Borel σ-algebra
(these five are instance arguments of the field), for every Haar measure `μ` on `G` with
`μ J = 1` and all Schwartz–Bruhat functions `t u : SchwartzBruhat G` such that

- `t g = h g` for every `g`, and
- `u g = J.indicator (fun _ => 1) g` for every `g`, that is, `u` is the characteristic
  function of `J`,

both of the following hold:

1. for every proof `hρ` that `ρ` is smooth,
   `Hecke.integratedAction μ ρ hρ t = c • Hecke.integratedAction μ ρ hρ u`, where
   `Hecke.integratedAction μ ρ hρ f` is the operator `ρ(f) = ∫ f(g) ρ(g) dμ(g)` on `V`;
2. for every proof `hρ` that `ρ` is admissible and every complex-linear endomorphism `T` of
   `V`, `twistedDistribution μ ρ hρ T t = c * twistedDistribution μ ρ hρ T u`, where
   `twistedDistribution μ ρ hρ T f` is the trace of the finite-rank operator `ρ(f) ∘ T`.

The predicate does not assert that such `t` and `u` exist. It is stated for all test
functions with the prescribed values, so that it applies to every way of reading a spherical
function as a Schwartz–Bruhat function on the group and to the characteristic function of `J`
in any form, for instance `Hecke.TestFunction.subgroupIndicator` of an open subgroup with
underlying set `J`. Neither trace is divided by the other: the twisted trace of `u` may
vanish.

## Statements

### A place of the field: `CuspidalLocalSphericalCharacterStatement`

The data are:

- a number field `K : Type u` whose adele quotient is compact
  (`CompactSpace (AdeleQuotient K)`) and a natural number `r`;
- a cuspidal operator realization `R : CuspidalOperatorRealization K r` of `GL_{r+1}` over
  `K` and a spectral presentation `D : CuspidalSpectralPresentation.{u, uW} R`;
- a finite place `w` of `K` outside the exceptional set of the spectral system of `D`
  (`hw : w ∉ D.spectralSystem.exceptional`).

Write `K_w = w.adicCompletion K`, `F = CompletionPadic.padicField w` (the field `K_w` as a
finite extension of `ℚ_p`, `p` the residue characteristic of `w`),
`G = FiniteLocalGL K (r + 1) w = GL_{r+1}(K_w)` with the topology of the completion `K_w`,
and `J = FiniteAdelicGL.localIntegral K (r + 1) w`, the subgroup `GL_{r+1}(𝒪_w)` of `G`. The
spherical Hecke algebra `SphericalHeckeAlgebra F r` consists of the locally constant
compactly supported complex functions on `GL_{r+1}(K_w)` that are bi-invariant under
`GL_{r+1}(𝒪_w)`, with convolution for `sphericalHaar F r`, the Haar measure giving
`GL_{r+1}(𝒪_w)` mass one.

The statement is: there is a homomorphism of complex algebras
`χ : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ` such that

1. `IsSatakeCharacter F r (D.spectralSystem.eigenvalues w hw) χ`: for every `i`, the value
   of `χ` on the standard Hecke element `standardHeckeElement F r i` is
   `standardHeckeScalar F s i` for the eigenvalues `s = D.spectralSystem.eigenvalues w hw`
   that the presentation supplies at `w`;
2. if `R` has a unitary central character (`HasUnitaryCentralCharacter R`), then for every
   `h : SphericalHeckeAlgebra F r`

   - `‖χ h‖ ≤ ∫ ‖h g‖ d(sphericalHaar F r)(g)`, and
   - `χ (star h)` is the complex conjugate of `χ h`, where `star h (g)` is the complex
     conjugate of `h (g⁻¹)`;
3. for every `h : SphericalHeckeAlgebra F r`,

   ```lean
   HasSphericalScalar (G := FiniteLocalGL K (r + 1) w) (D.localComponent w).representation
     (FiniteAdelicGL.localIntegral K (r + 1) w : Set (FiniteLocalGL K (r + 1) w))
     (fun g => h g) (χ h)
   ```

   that is, in the local component of `D` at `w`, the function `h` acts as `χ h` times the
   characteristic function of `GL_{r+1}(𝒪_w)`, in the sense of the predicate above: for every
   Haar measure `μ` on `G` with `μ(GL_{r+1}(𝒪_w)) = 1`, every test function `t` with the
   values of `h` and every test function `u` with the values of the characteristic function
   of `GL_{r+1}(𝒪_w)`, the operator of `t` is `χ h` times the operator of `u`, and for every
   endomorphism `T` of the space of the component the twisted trace of `t` is `χ h` times
   the twisted trace of `u`.

The statement does not say that `χ` is unique; it is, because a Satake character at given
eigenvalues is unique (`IsSatakeCharacter.unique`, module
`Langlands.BaseChange.UnramifiedHecke`).

### A place above a place of a subfield: `CuspidalTowerSphericalCharacterStatement`

The data are:

- number fields `K L : Type u` in one universe, with `L` an algebra over `K` and the adele
  quotient of `L` compact, and a natural number `r`;
- a cuspidal operator realization `R : CuspidalOperatorRealization L r` and a spectral
  presentation `D : CuspidalSpectralPresentation.{u, uW} R`;
- a finite place `v` of `K` and a place `q : FinitePlacesAbove L v` of `L` above `v` with
  `hq : q.1 ∉ D.spectralSystem.exceptional`.

Write `F = FiniteExtension.towerPadicField v q.1` (module
`Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm`): the completion `L_q` as a finite
extension of `ℚ_p` through the embedding `ℚ_p → K_v → L_q`, where `p` is the residue
characteristic of `v`. The index prime of this p-adic field is that of `v`, so that the
spherical Hecke algebras of `K_v` and of the completions above `v` are algebras over p-adic
fields with one index, as the unramified base change homomorphism between them requires.

The statement is the one above with `F` in place of `CompletionPadic.padicField w`: there is
`χ : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ` such that

1. `IsSatakeCharacter F r (D.spectralSystem.eigenvalues q.1 hq) χ`;
2. if `HasUnitaryCentralCharacter R`, then `‖χ h‖ ≤ ∫ ‖h g‖ d(sphericalHaar F r)(g)` and
   `χ (star h)` is the complex conjugate of `χ h`, for every `h : SphericalHeckeAlgebra F r`;
3. for every `h : SphericalHeckeAlgebra F r`,

   ```lean
   HasSphericalScalar (G := FiniteLocalGL L (r + 1) q.1) (D.localComponent q.1).representation
     (FiniteAdelicGL.localIntegral L (r + 1) q.1 : Set (FiniteLocalGL L (r + 1) q.1))
     (fun g => h g) (χ h)
   ```

   on the group `GL_{r+1}(L_q)` with the topology of the completion `L_q`.

The field `K` enters only through the packaging `F`; no finiteness of `L` over `K` is assumed.

## Sources

The spherical Hecke algebra of an unramified group is commutative and acts on the line of
spherical vectors of an irreducible unramified representation by a character, which the
Satake isomorphism identifies with evaluation at the Satake parameter: Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §4.2,
printed p. 37 (the Satake isomorphism for the Hecke algebras `ℋ_E`, `ℋ_F`). In the comparison
of trace formulas the representations are separated "by using their components at infinity
and their Hecke eigenvalues" (Chapter 1, §6.3, printed p. 55, before (6.2)), with unramified
test functions at almost all finite places; there the trace of a spherical function on an
unramified local component of a cuspidal representation is its character value. The two
statements here are a derived form of this local input for the local components
`D.localComponent w` of a spectral presentation: they give the identity of operators behind
the trace identity, keep an arbitrary endomorphism in the trace (as a twisted trace or the
trace of a tensor product over several places needs), allow every Haar measure normalized on
the integral subgroup and every form of the test functions, and record the two properties of
the character under a unitary central character that a separation argument for a family of
Hecke eigenvalue systems uses.

## Proof

The proof transports `sphericalCharacterPackage` (module
`Langlands.BaseChange.SphericalCharacterPackage`), which is the statement for an irreducible
admissible representation of `GL_{r+1}` of an abstract p-adic field `F`, with its canonical
topology and the measure `sphericalHaar F r`.

*Abstract field, all measures and tests.* Let `F` be a p-adic field and `ρ` a representation
of `GL_{r+1}(F)` with `ρ(h) = c • ρ(1)` for a spherical function `h`, the unit `1` of the
spherical Hecke algebra and the measure `sphericalHaar F r`. In the canonical topology, a
Haar measure `μ` giving the spherical subgroup mass one equals `sphericalHaar F r` by
uniqueness of Haar measure (the scalar between them is one, as both give that subgroup mass
one), the σ-algebra is the Borel σ-algebra, a test function with the values of `h` is the
function underlying `h`, and a test function with the values of the characteristic function
of the spherical subgroup is the function underlying the unit. So the operator identity holds
for all such `μ`, `t`, `u` (`operatorScalingAt_canonical`). This property is stated for an
explicit topology on the group (`OperatorScalingAt`), so that it can be carried along an
equality of topologies by substitution; for the topology of the ambient instance it gives
`HasSphericalScalar`, the trace identity following from the operator identity by
`twistedDistribution_eq_mul_of_integratedAction_eq_smul`.

*Completion of a number field.* Let `S` be a local realization at a finite place `w` of a
number field `K` (a subspace of automorphic forms stable under `GL_{r+1}(K_w)`) that is
irreducible and admissible and has spherical Hecke spectrum `s`. Its canonical p-adic object
`S.padicObject` is the same representation regarded over `CompletionPadic.padicField w`, and
has the same spectrum. The topology of `GL_{r+1}(K_w)` from the completion equals the
canonical one (`FiniteAdelicGL.localGL_topology_eq`), and the subgroup
`FiniteAdelicGL.localIntegral K (r + 1) w` equals the spherical subgroup
(`FiniteAdelicGL.localIntegral_eq_sphericalSubgroup`). So the abstract result gives the
character with its three properties for `S` and the packaging `CompletionPadic.padicField w`.

*Other packagings.* The statement for `S` is formulated for an arbitrary prime `p`, ring
homomorphism `f : ℚ_p → K_w` and proof that `K_w` is finite-dimensional over `ℚ_p` through
`f`, which together package `K_w` as a p-adic field. If `p` is the residue characteristic of
`w` and `f` is the canonical embedding with its prime index transported
(`CompletionPadic.padicMapAt`), substituting the two equalities reduces it to the canonical
packaging. For a place `q` of `L` above a place `v` of `K`, the residue characteristics of
`q` and `v` agree (`CompletionPadic.residuePrime_eq`) and the embedding `ℚ_p → K_v → L_q` of
`FiniteExtension.towerPadicField v q` is the transported canonical embedding of `L_q`
(`CompletionPadic.completionMap_comp_padicMap`).

*Cuspidal components.* For a spectral presentation `D` and a place `w` outside its
exceptional set, the local factor at `w` is irreducible and admissible
(`D.unramified.irreducible`, `D.unramified.admissible`), hence so is the local component
`D.localComponent w`, which is equivalent to it
(`FiniteTensorPresentation.localComponent_isIrreducible_iff`,
`FiniteTensorPresentation.localComponent_isAdmissible_iff`), and the component has spherical
Hecke spectrum `D.spectralSystem.eigenvalues w hw` (`CuspidalSpectralPresentation.hasSpectrum`).
If the realization has a unitary central character, it carries a positive definite Hermitian
form invariant under the finite adelic group
(`CuspidalOperatorRealization.exists_compactInvariantForm`), which restricts to an invariant
positive definite form on the local component
(`CuspidalSpectralPresentation.localUnitaryForm`); so the component is unitarizable and the
bound and the adjoint property of `sphericalCharacterPackage` apply.

`localSphericalCharacter` and `localTowerSphericalCharacter` take a specified
actual spherical spectrum with irreducibility and admissibility of the local
component. These forms give the same character and operator identities for the
specified spectrum. Their bounds and star identities apply given unitarizability.
