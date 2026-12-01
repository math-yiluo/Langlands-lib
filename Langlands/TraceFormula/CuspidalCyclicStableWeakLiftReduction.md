# Reduction of the σ-stable weak lift to one place at a time (proof)

Module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReduction`, namespace
`Langlands.TraceFormula`. The theorem

- `cuspidalCyclicStableWeakLiftReduction :
  CuspidalCyclicStableWeakLiftReductionStatement.{u, uV, uW}`

proves the implication

`Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{u, uW} →
  CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW} →
    CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}`

stated in `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReductionStatement`. It uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`. The main proof runs with
`set_option maxHeartbeats 4000000`: it handles ten families indexed by the places of `K` (the
lifts `T v`, `P v` and their eight clauses), and the heartbeat count is cumulative over the
declaration.

The module declares no instances. It makes the five `AddCommGroup` instances of
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement` local instances, as the
statement modules do. The auxiliary declarations are in the namespace
`Langlands.TraceFormula.StableWeakLiftGluing`.

## Auxiliary results

Throughout, `S : CuspidalOperatorRealization F r` over a number field `F` with compact adele
quotient, and `P : CuspidalSpectralPresentation.{u, uW} S`.

- `hasSpectrum_of_local_equiv` in `Langlands.Automorphic.LocalSphericalSpectrumTransport` shows that an equivalence `A.representation.Equiv B.representation` of
  local realizations of `GL_{r+1}(F_v)`, with `A` irreducible and admissible, carries
  `A.HasSphericalHeckeSpectrum s` to `B.HasSphericalHeckeSpectrum s`. It is
  `hasSphericalHeckeSpectrum_iff_of_equiv` (module
  `Langlands.Representation.Unramified.HeckeOperators`) for the `p`-adic objects
  `LocalRealization.padicObject` of `A` and `B`.
- `exists_integralFixed_factor`: if the local component `P.localComponent v` has a spherical
  spectrum, the local factor `P.localFactor v` has a nonzero vector fixed by
  `localIntegral F (r + 1) v`. The spectrum gives a nonzero spherical vector of the component;
  `localIntegral_eq_sphericalSubgroup` (module
  `Langlands.Global.FiniteAdelicGL.PadicComparison`) identifies the two integral subgroups, and
  the inverse of the equivalence `P.presentation.localComponentEquiv` (factor to component)
  carries the vector to the factor. `integralFixedFactor` chooses such a vector.

### Change of the exceptional set

Let `U` be a finite set of places, `s v hv` Satake parameters for `v ∉ U`, and `hs` the
hypothesis that `P.localComponent v` has the spherical spectrum `s v hv` for every `v ∉ U`.

- `reducedReference`: at the places of `P.tensorExceptional` outside `U` it is the chosen
  integral-fixed vector `integralFixedFactor`, and elsewhere it is `P.reference v`. It is fixed by
  the integral subgroup and nonzero outside `P.tensorExceptional ∩ U`
  (`reducedReference_fixed`, `reducedReference_ne_zero`), and equal to `P.reference v` outside
  the finite set `P.tensorExceptional` (`reducedReference_eventually`).
- `reducedTensorPresentation`: the finite tensor presentation of the same finite slice
  `P.finiteSlice.subspace`, with the same local factors, the exceptional set
  `P.tensorExceptional ∩ U` and the references `reducedReference`. Its equivalence is the
  composite of `tensorEquivOver` (module `Langlands.Global.FiniteAdelicGL.TensorEquiv`), applied
  to the identity equivalences of the local factors (the two families of references agree at
  almost every place), with the old equivalence `P.presentation.equiv`.
- `reducedLocalComponentEquiv`: the local components of the old and new tensor presentations at
  each place are equivalent, through the inverse of the old `localComponentEquiv` and the new one.
- `reduced`: the cuspidal spectral presentation of `S` with this tensor presentation, the
  exceptional set `U` and the eigenvalues `s`. Its unramified data use the irreducibility and
  admissibility of the local components (hypothesis `hIA`), transferred to the local factors by
  `localComponent_isIrreducible_iff` and `localComponent_isAdmissible_iff`; the spectrum at
  `v ∉ U` is `hs v hv` transferred by `hasSpectrum_of_local_equiv` along
  `reducedLocalComponentEquiv`. `reduced_exceptional` and `reduced_eigenvalues` hold by `rfl`.
- `nonempty_reduced_localComponent_equiv`: the local components of `P` and of `reduced` are
  equivalent at every place. After unfolding `CuspidalSpectralPresentation.localComponent` and
  `reduced` (`dsimp only`), this is `reducedLocalComponentEquiv`. The proof runs with
  `set_option maxHeartbeats 1800000` and `set_option backward.isDefEq.respectTransparency false`,
  so that the unfolded local component of `reduced` is recognized as the local component of
  `reducedTensorPresentation`.
- `exists_presentation_exceptional_eq` packages the three facts: there is a presentation `Q` of
  `S` with `Q.spectralSystem.exceptional = U`, with eigenvalues `s v hv` at every `v ∉ U`, and with
  local components equivalent to those of `P` at every place. The main proof uses only this
  existential, so that it never unfolds `reduced`.

### Comparison of lifts

- `nonempty_localComponent_equiv_of_isoClass_eq`: if `T.isoClass = T'.isoClass`, then
  presentations `P` of `T` and `Q` of `T'` have equivalent local components at every place `w`
  where both are irreducible. From `CuspidalOperatorRealization.isoClass_eq_iff` take an
  equivalence `e`; the transport `P.transport e` is a presentation of `T'` whose local component
  at `w` has the class of that of `P` (`transport_localComponent_isoClass`); and
  `nonempty_localComponent_equiv` (module `Langlands.Automorphic.AssociatedPresentationComparison`)
  compares the two presentations of `T'` at `w`.
- `isoClass_eq_of_common_weakBaseChange`: under `CuspidalEulerConstituentRecoveryStatement.{u, uW}`,
  if two presentations `P` of `T` and `Q` of `T'` over `L` both have spectral systems that are
  arithmetic weak base changes of the spectral system of the same presentation `D` over `K`,
  then `T.isoClass = T'.isoClass`. By `PositiveRankCuspidalClass.ofFixedRank_injective` it
  suffices to compare the positive-rank classes, and
  `HeckeIsolation.eq_of_sameEulerPolynomials` (module
  `Langlands.TraceFormula.CuspidalHeckeFamilyIsolation`), with the recovery statement at `L`,
  reduces this to equal Euler polynomials at almost all places of `L`. The two weak base change
  conditions hold on cofinite sets of places of `K`, hence, by `tendsto_under_cofinite` (module
  `Langlands.Global.AdelicFunctoriality.Inclusion`), at almost all places `w` of `L` through
  `w.under (𝓞 K)`. There both systems have at `w` the Satake parameters of `D` at `w.under`
  raised to the residue degree, so their Euler polynomials agree.
- `completionPlaceAboveEquiv`: an equivalence of representations of `GL_n(L_w)` is an
  equivalence of their pullbacks to `GL_n(K_v)` under `completionPlaceAboveRepresentation`, with
  the same linear equivalence.

## The main proof

Introduce the two premises `hrec` and `hat` and the data of `CuspidalCyclicStableWeakLiftStatement`.
Apply `hat` at every finite place `v` of `K` and choose (`choose`) the lifts: families `T v`,
`P v` and the clauses `hTu` (unitary central character), `hPw` (weak base change), `hPsph`
(spherical spectra above `v`), `hPsplit` (isomorphism above a split `v`), `hPIA` (irreducible and
admissible components), `hTσ` (`σ`-stability), `hP₁` and `hP₂` (supercuspidal components above
`v₁` and `v₂`).

1. **One class.** By `isoClass_eq_of_common_weakBaseChange` with `hrec`, `hPw v` and `hPw v₁`,
   `(T v).isoClass = (T v₁).isoClass` for every `v`. By
   `nonempty_localComponent_equiv_of_isoClass_eq` and `hPIA`, the local components of `P v` and
   `P v₁` are equivalent at every place `w` of `L` (`hloc`).
2. **The good places.** Let `G v` be the condition of clause 3: `v ∉ D.spectralSystem.exceptional`
   and every place above `v` has ramification index one. Let `U` be the set of places `w` in
   `(P v₁).exceptional` with `¬ G (w.under (𝓞 K))`; it is finite, and no place above a place
   with `G` is in `U` (`finitePlacesAbove_under`, module
   `Langlands.Global.AdelicFunctoriality.Norm`).
3. **The new Satake parameters.** For `w ∉ U`, let `s w` be
   `(D.spectralSystem.eigenvalues (w.under (𝓞 K)) _).power (w.asIdeal.inertiaDeg (𝓞 K))` if
   `G (w.under (𝓞 K))`, and the eigenvalues of `P v₁` at `w` otherwise (then `w` is outside
   `(P v₁).exceptional` by the definition of `U`). The local component of `P v₁` at `w` has the
   spherical spectrum `s w`: in the first case, `hPsph` at `w.under (𝓞 K)` gives it for
   `P (w.under (𝓞 K))`, and `hasSpectrum_of_local_equiv` transports it along `hloc`; in the
   second case it is `(P v₁).hasSpectrum`.
4. **The glued presentation.** `exists_presentation_exceptional_eq` for `P v₁`, `U`, `s` and
   `hPIA v₁` gives `Q` with exceptional set `U`, eigenvalues `s` and local components equivalent
   to those of `P v₁`. The lift is `T v₁` with the presentation `Q`.
5. **Clause 3.** At `v` with `G v`, the places above `v` are not in `U`, which is the exceptional
   set of `Q`, and the eigenvalues of `Q` at `w` are `s w`, which by the first case of step 3
   (with `w.under (𝓞 K) = v`) are the residue-degree powers of the eigenvalues of `D` at `v`.
6. **The other clauses.** Clause 1 is `hTu v₁` and clause 6 is `hTσ v₁`. Clause 2 is `hPw v₁`
   with its eigenvalue condition replaced, on the same cofinite set, by clause 3 (which applies
   there because the condition of `hPw v₁` includes `G`). Clause 4 at a split `v` and `w` above
   `v`: `hPsplit v` gives an equivalence for `P v`, and `hloc` with the equivalence from `Q`
   identifies the local component of `Q` at `w` with that of `P v`; `completionPlaceAboveEquiv`
   pulls this back to `GL_{r+1}(K_v)`. Clause 5 transfers `hPIA v₁` along the equivalences of
   local components (`isIrreducible_iff_of_equiv`, `isAdmissible_iff_of_equiv`), and clause 7
   transfers `hP₁ v₁` and `hP₂ v₁` along them (`LocalRealization.IsSupercuspidal.of_isoClass_eq`,
   module `Langlands.Automorphic.SupercuspidalComponent`).

## Relation to the literature

The argument is the standard passage from trace-formula comparisons with prescribed local tests
to a single cuspidal representation, as in Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter 1, §6.3, and Chapter III, §4: each
comparison determines a cuspidal representation by its Hecke eigenvalues at almost all places,
and strong multiplicity one (Jacquet–Shalika 1981, Theorem 4.4, through
`CuspidalEulerConstituentRecoveryStatement`) shows that these representations are the same. The
change of reference vectors in step 4 has no counterpart in the literature; it adapts the fixed
presentation data of `CuspidalSpectralPresentation` to the local properties.
