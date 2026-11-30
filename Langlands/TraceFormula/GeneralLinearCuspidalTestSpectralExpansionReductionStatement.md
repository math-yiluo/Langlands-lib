# Reduction of the cuspidal-test spectral expansion for `GL_n` to constituent recovery (statement)

The module defines the proposition
`Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionReductionStatement`. It does
not prove it.

## Statement

```
GeneralLinearCuspidalTestSpectralExpansionReductionStatement : Prop :=
  Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{0, 0} →
    GeneralLinearCuspidalTestSpectralExpansionStatement
```

- The premise `CuspidalEulerConstituentRecoveryStatement.{0, 0}`
  (`Langlands/Automorphic/Unramified/CuspidalSpectralRigidityStatement.lean`) is the
  Euler-polynomial form of Jacquet–Shalika's recovery of cuspidal constituents, for number
  fields `F : Type` with compact adele quotient and for spectral systems attached through
  spectral presentations whose factors lie in the universe `0`. For two finite lists of full
  cuspidal classes (`PositiveRankCuspidalClass F`, mixed positive ranks) with attached spectral
  systems, if the products of the local Euler polynomials of the two lists agree at all finite
  places outside a finite set, then the lists agree up to a bijection of the indices.
- The conclusion `GeneralLinearCuspidalTestSpectralExpansionStatement`
  (`Langlands/TraceFormula/GeneralLinearCuspidalTestSpectralExpansionStatement.lean`) says that
  for every number field `E` and every `n`, the cuspidal subspace of the canonical `L²([GL_n])`
  contains a family `P j` of irreducible closed invariant subspaces such that (3) for every test
  function `f` all of whose two-sided translates have vanishing constant terms at one finite
  place, if `R(f)` is trace class then the traces of its compressions to the `P j` are defined and
  sum to `tr R(f)`; and (4) two members `P j`, `P k` whose `GL_n(O_p)`-fixed vectors carry one
  Hecke character at every finite place `p` outside a finite set have `j = k`.

The universe levels are those of the conclusion: its number fields lie in `Type`, and the
spectral presentations used in its proof can be taken with factors in `Type`.

## Why the implication holds

Conclusions 1 to 3 of the target do not need the premise.

1. *Decomposition.* In the Library's positive-quotient model of `L²([G])` the cuspidal
   subspace is the Hilbert sum of irreducible closed invariant subspaces
   (`groupSchemeFullAEL2CuspidalCompactness`, `groupSchemeFullAEL2CuspidalDecomposition`;
   Getz–Hahn, Theorem 9.1.2 and Corollary 9.1.3). The isometry
   `RestrictionSplitCentre.canonicalL2Equiv` carries these summands to irreducible closed
   invariant subspaces `P j` of the canonical `L²([G])`, contained in
   `canonicalFullAEL2CuspidalSubmodule` by `mem_canonicalFullAEL2CuspidalSubmodule_iff`, and
   pairwise orthogonal.
2. *Cuspidal image.* For `f` as in conclusion 3, `generalLinearCuspFormLocalVanishing` and
   `generalLinearRadicalIntegralVanishing` turn the condition at the place `u` into the
   vanishing of the integrals of the translates of `f` over the adelic unipotent radicals of all
   proper rational parabolic subgroups, and `groupSchemeCuspidalImage` gives that `R(f)` maps
   `L²([G])` into the cuspidal subspace (Getz–Hahn, Lemma 16.4.2).
3. *Traces.* `hilbertSumTrace` restricts the trace of `R(f)` to the cuspidal subspace and splits
   it over the summands.

Conclusion 4 uses the premise. For `n = 0` the quotient `[GL_0]` is a point, `L²([GL_0])` has
dimension at most one, and two irreducible closed invariant subspaces coincide. For `n = r + 1`:

4. *Realizations.* `generalLinearCanonicalCuspidalSummandRealization` writes `P j` and `P k` as
   the closures of the classes of the forms of cuspidal realizations `S_j` and `S_k`, through
   injective class maps that intertwine the actions of the finite local groups (Getz–Hahn,
   Theorem 9.7.3). `cuspidalSpectralAttachmentExistence` supplies spectral presentations of
   `S_j` and `S_k`; at a finite place outside the exceptional set of a presentation its local
   component has a nonzero spherical vector on which the standard spherical Hecke operators act
   by the standard Hecke scalars of the Satake parameters.
5. *Hecke scalars.* A nonzero spherical vector of the local component of `S_j` at `p` is carried
   to a nonzero `GL_n(O_p)`-fixed smooth vector in `P j`. The spherical Hecke algebra of
   `GL_n(E_p)` and the algebra `Corner μ (GL_n(O_p))` of the target are related by the
   identification of `GL_n(E_p)` with the local points of the group scheme; the two Haar
   measures differ by a positive constant. Hence, at every `p` outside the finite set of the
   target and the exceptional sets of both presentations, the standard Hecke scalars of `S_j`
   and of `S_k` are the same multiples of the values of the common character `χ`, so they are
   equal. The Satake parameters at `p`, and the local Euler polynomials, of `S_j` and `S_k`
   agree (Getz–Hahn, Proposition 7.1.2).
6. *Strong multiplicity one and multiplicity one.* The singleton case of the premise identifies
   the cuspidal classes of `S_j` and `S_k` (Jacquet–Shalika 1981, II, Theorem 4.4; Getz–Hahn,
   Theorem 11.7.2 is the corresponding statement for isomorphic local components).
   `cuspidalOperatorMultiplicityOne` then gives `S_j = S_k` (Shalika; Getz–Hahn,
   Theorem 11.4.3), so `P j = P k`. The summands of the decomposition are pairwise orthogonal
   and nonzero, hence `j = k`.

## Sources and provenance

This is derived content: the proposition records that the target follows from the cited
recovery theorem together with results of the Library.

- H. Jacquet and J. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981), 777–815, registered `jacquet-shalika-1981-euler-ii`,
  Theorem 4.4 and its proof, p. 809 (PDF p. 34): recovery of the cuspidal constituents of an
  isobaric representation from its Satake parameters at almost all places.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300 (2024), registered
  `getz-hahn-2024-automorphic-representations`: Proposition 7.1.2, p. 184 (PDF p. 197);
  Theorem 9.1.2 and Corollary 9.1.3, p. 241 (PDF p. 253); Theorem 9.7.3, pp. 265–266
  (PDF pp. 277–278); Theorem 11.4.3, p. 303 (PDF p. 314); Theorem 11.7.2, p. 309
  (PDF p. 320); Lemma 16.4.2, p. 430 (PDF p. 438).
- J. A. Shalika, *The multiplicity one theorem for `GL_n`*, Ann. of Math. (2) 100 (1974),
  171–193, registered `shalika-1974-multiplicity-one`, Theorem 5.5, p. 187.
