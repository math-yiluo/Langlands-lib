# The σ-stable weak lift at one place: reduction to the split centre

Module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceSplitCentre`
states a version of `CuspidalCyclicStableWeakLiftAtPlaceStatement` for cusps
trivial on their split centre and proves that it implies the full statement.

## Statements

`CuspidalCyclicStableWeakLiftAtPlaceOnSplitCentre` (universes `u`, `uV`, `uW`)
has the hypotheses and conclusions of `CuspidalCyclicStableWeakLiftAtPlaceStatement`
(number fields `K`, `L` in universe `u`, `L/K` cyclic of degree `l ≠ 1` with
generator `σ`, split with cyclic shift action at every infinite place, `r ≠ 0`,
a cuspidal operator realization `S` of `GL_{r+1}` over `K` with unitary central
character and a spectral presentation `D` with irreducible admissible finite
components, supercuspidal at two distinct split places `v₁`, `v₂`; for every
finite place `v` a realization `T` over `L` and a presentation `P` of `T`), with
two differences:

* the additional hypothesis `CuspidalPairPoles.IsTrivialOnSplitCentre S`;
* clause 3 reads: if every place `w` of `L` above `v` has ramification index
  one, then for every `s` with `(D.localComponent v).HasSphericalHeckeSpectrum s`
  and every `w` above `v`, `(P.localComponent w).HasSphericalHeckeSpectrum (s.power f_w)`,
  where `f_w` is the residue degree of `w`.

The second form does not refer to the exceptional set of `D`. Since a
presentation satisfies `(D.localComponent v).HasSphericalHeckeSpectrum (D.spectralSystem.eigenvalues v hv)`
for every `v` outside its exceptional set (`CuspidalSpectralPresentation.hasSpectrum`),
it implies clause 3 of `CuspidalCyclicStableWeakLiftAtPlaceStatement`.

`CuspidalCyclicStableWeakLiftAtPlaceSplitCentreReductionStatement` asserts that
`CuspidalCyclicStableWeakLiftAtPlaceOnSplitCentre.{u, uV, uW}` implies
`CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW}`, and
`cuspidalCyclicStableWeakLiftAtPlace_of_onSplitCentre` proves it.

## Proof

`cuspidalUnitaryNormPowerTwist` gives a real `t` such that the twist of `S` by
`χ ∘ det`, `χ = ‖·‖^{it}` (`HeckeCharacter.normPower K (t i)`), is trivial on the
split centre. The character `χ` is unramified at every finite place
(`HeckeCharacter.normPower_isUnramifiedAt`) and its norm pullback to `L` is
`‖·‖^{it}` of `L` (`normComp_normPower`). The twisted cusp has unitary central
character (`cuspidalSplitCentreUnitaryCentralCharacter`), the twisted
presentation `D.heckeDeterminantTwist χ` has irreducible admissible components
and is supercuspidal at `v₁`, `v₂` (`heckeDeterminantTwistSupercuspidal`). The
split-centre version applied to it gives `T'` and `P'`, and the lift is
`T = T'.heckeDeterminantTwist ν`, `P = P'.heckeDeterminantTwist ν` with
`ν = (χ⁻¹) ∘ N_{L/K}` (`(χ⁻¹).normComp`). The clauses transfer as follows
(helper results in the namespace `LiftSplitCentre`):

1. Unitary central character: if `ω` is the central character of `T'`, then
   `T` has central character `ν^{r+1} ω`, unitary since `χ` is
   (`hasUnitaryCentralCharacter_twist_inv`).
2. Arithmetic weak base change (`isArithmeticWeakBaseChangeOf_untwist`): at
   almost every place `p`, the spectrum of `P` at `w | p` is that of `P'`
   scaled by the value `ν(ϖ_w)`, and the spectrum of `D.heckeDeterminantTwist χ`
   at `p` is that of `D` scaled by `χ(ϖ_p)`. At a place of ramification index
   one, `ν(ϖ_w) = χ(ϖ_p)^{-f_w}` (`HeckeCharacter.normComp_finiteUniformizerValue`),
   so the scalings cancel in `f_w`-th powers (`scale_normComp_inv_power`, from
   `Eigenvalues.power_scale` and `Eigenvalues.scale_scale`).
3. Spherical spectra (`hasSpectrum_untwist`): a spherical spectrum `s` of
   `D.localComponent v` gives the spectrum `s` scaled by `χ(ϖ_v)` for the
   twisted presentation (`hasSpectrum_heckeDeterminantTwist`, built on
   `LocalRealization.hasSphericalHeckeSpectrum_heckeDeterminantTwist`); the
   split-centre clause gives its `f_w`-th power for `P'` at `w`, and twisting
   back by `ν` gives `s.power f_w` by the same cancellation.
4. Split places (`completionPlaceAbove_untwist`): at a place `v` that splits
   with cyclic shift action, every completed embedding `K_v → L_w` is bijective
   (`completionMap_bijective_of_cyclicShiftSplit`), so the local norm of the
   image of `x ∈ K_v` is `x` (`localNorm_completionMap_of_bijective`). Hence the
   pullback to `GL_{r+1}(K_v)` of the twist by `ν_w ∘ det` is the twist by
   `χ_v^{-1} ∘ det` of the pullback (`completionPlaceAbove_twist_normComp`). The
   equivalence for `P'` and `D.heckeDeterminantTwist χ`, twisted by
   `χ_v^{-1} ∘ det`, and the identification of the component of
   `D.heckeDeterminantTwist χ` with the twist of the component of `D` by
   `χ_v ∘ det` (`localTwistEquiv`) give the equivalence for `P` and `D`.
5. Irreducibility and admissibility pass through the twist
   (`heckeDeterminantTwist_localComponent_isIrreducible_iff`, `..._isAdmissible_iff`).
6. Galois stability: `ν = ‖·‖^{-it}` of `L` (`normPower_neg`), and
   `CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist_normPower`
   applies.
7. Supercuspidality above `v₁` and `v₂` passes through the twist
   (`heckeDeterminantTwistSupercuspidal`).

## Origin

The statement and its proof are derived content of the Library's adaptation of
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (Annals of Mathematics Studies 120, 1989), Chapter I, §6.3
(printed pp. 54–57). The Library's comparison of the trace formula with its
twisted form (`CyclicScalarFactoredSpectralComparisonStatement`) is set on the
quotients by the positive real scalars, so it sees only cusps trivial on the
split centre. Twisting by the unramified unitary character `|det|^{it}`
normalizes a cusp with unitary central character to this case, and the twist
commutes with base change because the norm pullback of `|·|^{it}` is `|·|^{it}`
of the extension. The reduction follows the Library's reduction
`cyclicStableCuspidalSpectralComparison_of_splitCentre` (module
`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonSplitCentre`),
with the twist applied to the cusp over `K` instead of the one over `L`.
