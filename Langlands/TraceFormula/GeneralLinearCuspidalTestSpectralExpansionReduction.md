# The spectral expansion on `L²([GL_n])` from constituent recovery

The module proves `GeneralLinearCuspidalTestSpectralExpansionReductionStatement`
(`GeneralLinearCuspidalTestSpectralExpansionReductionStatement.lean`) as
`generalLinearCuspidalTestSpectralExpansion_of_recovery`. That is, Jacquet–Shalika constituent
recovery, `CuspidalEulerConstituentRecoveryStatement.{0, 0}`, implies
`GeneralLinearCuspidalTestSpectralExpansionStatement`.

The premise is the full statement: for finite families `c : Fin p → …` and `d : Fin q → …` of
cuspidal classes with attached spectral systems, equal Euler polynomials of the two direct sums
at almost all places give a bijection `Fin p ≃ Fin q` matching the classes. The proof uses only
its instance for two one-element families (`p = q = 1`). This instance says that two cuspidal
classes with the same Euler polynomials at almost all places are equal.
`HeckeIsolation.recoveryAt_of_statement` specializes the premise to the field `E`, giving
`CuspidalEulerConstituentRecoveryAt.{0, 0} E`, and `canonicalCuspidal_eq_of_cornerCharacter`
applies it to one-element families through `HeckeIsolation.eq_of_sameEulerPolynomials`.

## Auxiliary results

- `Lp_two_exists_eq_smul_of_subsingleton`: in `L²` of a measure on a subsingleton space, every
  vector is a scalar multiple of a given nonzero vector. Every function on the space is constant.
  The constant value `a` of the nonzero vector is nonzero, so the vector with constant value `b`
  is `(b / a)` times it. On an empty space every vector is `0`.
- `subsingleton_canonicalQuotient_generalLinear_zero`: `[GL_0]` (`CanonicalQuotient`) is a
  subsingleton. `GeneralLinearGroupPoints.adelicHomeomorph` identifies `GL_0(𝔸_E)` with the
  units of the `0 × 0` matrices, a trivial group, and `[GL_0]` is a quotient of it
  (`LeftCosetSpace.mk_surjective`).
- `exists_ne_zero_mem_of_cornerCharacter`: assume constituent recovery
  (`CuspidalEulerConstituentRecoveryStatement.{0, 0}`). Let `P` and `Q` be
  irreducible closed invariant subspaces of the cuspidal subspace of the canonical `L²([GL_n])`
  satisfying the Hecke hypothesis of conclusion 4 of the target. That is, outside a finite set of
  finite places the Hecke algebra of `GL_n(O_p)` acts by one character on the fixed smooth vectors
  lying in `P` or `Q`. Then `P` and `Q` share a nonzero vector. Take a nonzero `x ∈ P`, which
  exists by irreducibility.
  - For `n = 0`, `Q` contains a nonzero vector `y`. By the two lemmas above `x` is a multiple of
    `y`, so `x ∈ Q`.
  - For `n = r + 1`, `canonicalCuspidal_eq_of_cornerCharacter`
    (`GeneralLinearCanonicalCuspidalStrongMultiplicityOne`) gives `P = Q`. It applies with
    `HeckeIsolation.recoveryAt_of_statement` and the compactness of the adele quotient
    (`compactSpace_adeleQuotient`).

## Proof of the reduction

Let `E` be a number field and `n : ℕ`. `canonicalCuspidalSummandExpansion` applied to `GL_n`
(`CanonicalCuspidalSummandExpansion`) gives a family `P j` of pairwise orthogonal irreducible
closed invariant subspaces of the cuspidal subspace. This is conclusions 1 and 2 of the target.
It also gives the trace expansion for trace-class `R(f)` with cuspidal range.

- *Conclusion 3.* A test function cuspidal at one finite place has cuspidal range by
  `generalLinear_canonicalIntegratedAction_mem_cuspidal` (`GeneralLinearCanonicalCuspidalImage`).
- *Conclusion 4.* Let `j ≠ k` satisfy the Hecke hypothesis. Keep only its third part, the action
  of the characters; the nonzero fixed vectors are not used.
  `exists_ne_zero_mem_of_cornerCharacter` gives a nonzero `x ∈ P j ∩ P k`. Orthogonality gives
  `⟪x, x⟫ = 0`, so `x = 0`, a contradiction.

The first three conclusions do not use constituent recovery. Only strong multiplicity one, for
`n ≥ 1`, does.
