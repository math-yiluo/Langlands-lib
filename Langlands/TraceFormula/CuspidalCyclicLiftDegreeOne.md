# Proof of the reduction of the spectral comparison to degree at least two

Module `Langlands.TraceFormula.CuspidalCyclicLiftDegreeOne`. The theorem
`Langlands.TraceFormula.cuspidalCyclicLiftSpectralComparisonDegreeReduction` proves
`CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement.{u, uV, uW}` (module
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement`).
Given `TwistedCharacterLocalIntegrabilityStatement.{u, u, u}` and the higher-degree statement
`CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement`, it proves
`CuspidalCyclicLiftSpectralComparisonPositiveRankStatement`. The helper results are in the
namespace `Langlands.TraceFormula.DegreeOne`. Like the statement modules, the module makes the
five `AddCommGroup` instances of
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement` local instances.

The [degree-one place comparison](../Automorphic/Unramified/DegreeOnePlaceComparison.md) identifies spectra at equal places and gives ramification index one at each finite place in a degree-one extension. Both lemmas use only place and spectral data.

## The case split

The proof introduces both premises and all hypotheses of the positive-rank statement. From the
first premise it obtains `CharacterLocalIntegrabilityStatement.{u, u}` by
`characterLocalIntegrability_of_twisted` (module
`Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction`). It then splits on `l = 1`. If
`l ≠ 1`, the higher-degree premise applied to the same data is the goal.
The rest of this page describes the case `l = 1`. It uses the local integrability premise, and
not the two supercuspidal places.

## Degree one: the global objects

`IsCyclicAlgebra σ 1` gives `finrank K L = 1` and `orderOf σ = 1`. So `σ` is the identity, and
the structure map `K → L` is bijective (`Algebra.finrank_eq_one_iff_bijective_algebraMap`). The
proof fixes a ring isomorphism `e : K ≃+* L` that is the structure map. For a finite place `w`
of `L`, the corresponding place `finitePlaceEquiv e w` of `K` is the place below `w`
(`DegreeOne.finitePlaceEquiv_eq_under`). Hence it equals `v` whenever `w` lies above `v`.

The list has one member. Its realization is the arithmetic transport
`S.arithmeticComap e.symm`, a cuspidal realization of `GL_{r+1}` over `L`. Its presentation `Q`
is built from the transported presentation `D.arithmeticComap e.symm`. That presentation has
local factors in the universe `uV` of `D`. At a place `w`, its factor is the factor of `D` at
`finitePlaceEquiv e w` pulled back along the completed transport
`AdelicGLTransport.localEquiv (r + 1) e w`. Its exceptional set is the transport of that of `D`,
and its spectra are those of `D` at the corresponding places.

- `DegreeOne.arithmeticComapLocalComponentEquiv` identifies each local component of the
  transported presentation with the local component of `D`, composed with the inverse of
  `localEquiv`. `DegreeOne.arithmeticComap_localComponent_irreducible_admissible` deduces that
  these local components are irreducible and admissible.
- `DegreeOne.mem_arithmeticComap_exceptional` and `DegreeOne.arithmeticComap_eigenvalues`
  describe the exceptional set and the spectra.
- `DegreeOne.exists_presentation_universe` moves the presentation to the universe `uW`. At each
  place it chooses an equivalent irreducible smooth factor with carrier in `uW`, using
  `exists_small_finiteLocalFactor`, as in `CuspidalSpectralPresentation.exists_small`. It then
  applies `CuspidalSpectralPresentation.mapFactors`. Its exceptional set is the original one,
  and the spherical data are rebuilt there by `FiniteTensorPresentation.unramifiedData`. The
  local components of the result `Q` are equivalent to those of the original presentation.

The global clause then holds as follows:

- unitary central character: `arithmeticComapUnitaryCentralCharacter`;
- places outside the exceptional set: for `v` outside the exceptional set of `D`, every `w`
  above `v` is outside the exceptional set of `Q`. The spectrum of `Q` at `w` equals that of the
  transported presentation (`CuspidalSpectralPresentation.spectralSystem_eigenvalues_eq`),
  hence that of `D` at `v`; `CyclicStableDescentReduction.eigenvalues_congr_place` reads the spectrum of `D` at
  the equal places `finitePlaceEquiv e w` and `v`. The residue degree is one
  (`inertiaDeg_eq_one_of_finrank_eq_one`), so this is the power required by the statement
  (`Eigenvalues.power_one`);
- arithmetic weak base change: the same facts hold at every place outside the finite
  exceptional set of `D`, and every ramification index is one
  (`CyclicStableDescentReduction.ramificationIdx_eq_one_of_finrank_eq_one`, from the sum formula
  `finitePlacesAbove_sum_ramification_inertia` and the residue degree one);
- the local components of `Q` are irreducible and admissible.

## Degree one: the local clauses

At every finite place `w` of `L`, the local component of `Q` is equivalent to `π_v ∘ ψ_w`.
Here `v` is the place below `w`, `π_v` is the local component of `D` at `v`, and `ψ_w` is the
inverse of `localEquiv (r + 1) e w`.

`DegreeOne.completionMap_eq_finiteCompletionEquiv` compares two maps `K_v → L_w`: the completed
embedding `FiniteExtension.completionMap` and the completed transport `finiteCompletionEquiv e w`.
They are equal because both are continuous and agree on the dense image of `K`.

At a place split with cyclic shift action, `DegreeOne.completionPlaceAboveEquiv` uses this
comparison: `ψ_w` composed with the completed embedding is the identity of `GL_{r+1}(K_v)`. So
the pulled-back component of `Q` is equivalent to `π_v`. The lemma `DegreeOne.split_of_equiv`
turns this equivalence into admissibility, irreducibility and equality of the character
distributions, which is clause 2 with `b = 1` and `a = 1`.

At a place `v` with a single place `w` above it,
`DegreeOne.isLiftAtDistinguishedTensor_of_degreeOne` proves `IsLiftAtDistinguishedTensor`. It
works with the algebra `E = K_v ⊗_K L`, its module
topology and the automorphism `σ_v` induced by `σ`. Since `σ` is the identity, so is `σ_v`
(`Algebra.TensorProduct.congr_refl`). The isomorphism `κ : E ≃+* K_v` is `tensorUniqueCompletion`
followed by the inverse of `finiteCompletionEquiv e w`. It is bicontinuous by
`tensorUniqueCompletion_bicontinuous`. It fixes `K_v` by the comparison of completions above.
The component of `Q` pulled back to `GL_{r+1}(E)` is equivalent to `π_v ∘ κ`.
`isSigmaLift_of_ringEquiv_of_characterLocalIntegrability` (module
`Langlands.BaseChange.DegreeOneAlgebraSigmaLift`) then gives the σ-lift with the identity
intertwiner and constant one. The lemma `DegreeOne.unique_of_isLiftAtDistinguishedTensor`
unpacks it into clause 3, with `b = 1` and `a` the constant of the lift. The support hypotheses
of clause 3 are not used.

The two lemmas `DegreeOne.nonempty_completionPlaceAboveEquiv` and
`DegreeOne.isLiftAtDistinguishedTensor_of_degreeOne'` restate the two local comparisons for a
place `w` above an arbitrary place `v` of `K`, given the equality of `v` with the place
corresponding to `w`. The main proof applies them in this form.

## Implementation notes

- The main `refine` gives the list as constant families over `Fin 1`, and
  `all_goals beta_reduce` removes the resulting beta-redexes.
- The ring isomorphism `e` is obtained from an existence statement, so that its definition is
  not unfolded during elaboration.
- The local comparisons are first proved at the place `finitePlaceEquiv e w`, and then restated
  for a place `w` above `v` through an equality of places. In the main proof `v` and `w` stay
  variables.
