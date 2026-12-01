# The spectral expansion on `L²([GL_n])` for tests cuspidal at one place (proof)

The module proves `GeneralLinearCuspidalTestSpectralExpansionStatement`
(`GeneralLinearCuspidalTestSpectralExpansionStatement.lean`) as
`Langlands.TraceFormula.generalLinearCuspidalTestSpectralExpansion`. For every number field `E`
and every `n`, the cuspidal subspace of the canonical `L²([GL_n])` contains a family `P j` of
irreducible closed invariant subspaces with two properties.

- *Expansion.* For a test function `f` cuspidal at one finite place with `R(f)` trace class, the
  compressions of `R(f)` to the `P j` are trace class and their traces sum to `tr R(f)`.
- *Strong multiplicity one.* Suppose that at every finite place `p` outside a finite set both
  `P j` and `P k` contain nonzero vectors fixed by `GL_n(O_p)`, and the Hecke algebra of
  `GL_n(O_p)` acts on these fixed vectors of both subspaces by one character. Then `j = k`.

## Proof

The proof is a single application of two Library theorems.

- `generalLinearCuspidalTestSpectralExpansion_of_recovery`
  (`GeneralLinearCuspidalTestSpectralExpansionReduction.lean`) proves
  `GeneralLinearCuspidalTestSpectralExpansionReductionStatement`. That statement says the
  target follows from `CuspidalEulerConstituentRecoveryStatement.{0, 0}`, the recovery of
  cuspidal constituents from their Euler polynomials at almost all places, for number fields in
  `Type` and spectral presentations in universe `0`. The family and its trace expansion come from
  the discrete decomposition of the cuspidal subspace and from the cuspidal image of a test
  function cuspidal at one place. Recovery is used only for strong multiplicity one.
- `cuspidalSpectralRigidity` (`CuspidalSpectralRigidityProof.lean`) proves
  `CuspidalSpectralRigidityStatement`, at any universes. That statement is a conjunction whose
  third part is `CuspidalEulerConstituentRecoveryStatement`. This is the numerical step of
  Jacquet–Shalika, *On Euler products and the classification of automorphic forms II* (1981),
  Theorem 4.4.

The theorem is `cuspidalSpectralRigidity.{0, 0}.2.2` passed to
`generalLinearCuspidalTestSpectralExpansion_of_recovery`.
