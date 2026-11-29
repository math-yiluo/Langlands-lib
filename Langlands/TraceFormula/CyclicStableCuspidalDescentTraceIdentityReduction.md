# Proof of the reduction of the stable cuspidal descent with a trace identity

The theorem `Langlands.TraceFormula.cyclicStableCuspidalDescentTraceIdentity_of_reduction`
proves `Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityReductionStatement`
at `{uF, uE, uV, uW}`. The reduction takes three premises and gives
`CyclicStableCuspidalDescentTraceIdentityStatement`.
[Reduction statement](CyclicStableCuspidalDescentTraceIdentityReductionStatement.md)

- `CyclicStableCuspidalSpectralComparisonStatement` gives the spectral comparison at `v`.
- `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement` gives equality of
  local traces on tests with norm determinants for members of the same weak base-change fibre.
- `Langlands.BaseChange.TwistedTraceRegularNonvanishingStatement` gives nonvanishing on tests
  supported in the σ-regular set, at universes `{uF, max uF uE, uE}`.

The reduction follows the last paragraph of the proof of Theorem 6.2(b) in Arthur–Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Chapter 1,
§6.3(b), printed p. 57. Identity (6.5) is the spectral comparison. The fibre description from
Chapter 3, Theorem 3.1 gives equality of local characters on norms. The nonzero twisted
character singles out a nonzero coefficient of the common local trace, as in the parallel
argument of Henniart–Lemaire, II.6.16–II.6.17, printed pp. 131–132.

## Hypotheses

The proof takes the cyclic number field extension `E/F` of degree `l` with generator `σ`
and compact additive adele quotients for both fields. Every infinite place of `F` is
completely split with cyclic-shift action. The distinct finite places `v₁` and `v₂` also
satisfy this splitting condition, and `v` has exactly one place `w` above it. The
`σ`-stable cuspidal realization `T` has unitary central character and presentation `P`.
Its components are supercuspidal at all places above `v₁` and `v₂`, and the component
at `w` is irreducible and admissible.

## Lean proof

1. The spectral comparison applied to these hypotheses gives a finite family `S_i` of lower
   cuspidal representations with presentations `D_i`, unitary central characters, and
   irreducible admissible components `π_{i,v}`. The given upper class is a weak base change
   of every `S_i`. It also gives admissibility of the pullback `Π_V` of `P`'s component at `w`
   to `GL_{r+1}(F_v ⊗_F E)`, a σ-intertwiner `A`, coefficients `a i`, and the trace-sum
   identity for fixed Haar measures `μF₀`, `μE₀`.
2. The proof installs the local-field, module-topology and Borel structures of the target.
   The injection `F → F_v` supplies characteristic zero for `F_v`. The published
   `cyclicAlgebraBaseChange` gives `IsCyclicAlgebra σv l` for `σv = id ⊗ σ`.
   `isIrreducible_uniquePlace_comp` gives irreducibility of `Π_V` through the isomorphism
   `F_v ⊗_F E ≃ E_w` for the unique place.
   [CyclicAlgebraBaseChange](../BaseChange/CyclicAlgebraBaseChange.md),
   [UniquePlaceTensor](../Global/AdelicFunctoriality/UniquePlaceTensor.md)
3. Nonvanishing applied to `Π_V`, `A` and `μE₀` gives a σ-regularly supported test `φ₀`
   with nonzero twisted trace. The fibre premise applied to `S_i` and `S_j` gives the
   local trace equality required by `exists_traceIdentity_const`.
4. `exists_traceIdentity_const` transfers `φ₀` to a test with norm determinants, uses
   nonvanishing to select an index `i₀`, and uses the fibre equality to get the scalar
   `c = Σ_i a i ≠ 0`. It gives the equality with this scalar for every Haar pair.
   The witnesses are `S_{i₀}`, `D_{i₀}`, the intertwiner `A`, and `c`, with the
   irreducibility, admissibility, unitarity and weak base-change data from the comparison.
   [RegularNormTraceIdentity](../BaseChange/RegularNormTraceIdentity.md)
