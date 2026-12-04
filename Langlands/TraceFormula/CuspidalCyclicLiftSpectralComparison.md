# The spectral comparison for a global cuspidal cyclic lift (proof)

Module `Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparison`, namespace
`Langlands.TraceFormula`. The theorem `cuspidalCyclicLiftSpectralComparison` proves
`CuspidalCyclicLiftSpectralComparisonStatement.{u, uV, uW}` (module
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement`). This is the spectral
comparison of Arthur–Clozel, Chapter 1, §6.3, for a cuspidal representation `S` of `GL_{r+1}`
over `K` that is supercuspidal at two distinct split places, lifted along a cyclic extension
`L/K` of any degree `l`, including `l = 1`. The statement's Markdown gives the sources and the
mathematical argument. This module contains no new argument: it assembles reductions proved
in the Library with the Library's proofs of their premises.

The module has three theorems.

- `cuspidalCyclicLiftSpectralComparison_of_weakLift` proves the statement from the σ-stable
  weak lift `CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}`, its only hypothesis.
- `cuspidalCyclicLiftSpectralComparison_of_weakLiftAtPlace` proves it from the σ-stable weak
  lift at one prescribed finite place, `CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV,
  uW}`, its only hypothesis.
- `cuspidalCyclicLiftSpectralComparison` applies the second theorem to the Library proof
  `cuspidalCyclicStableWeakLiftAtPlace` of the weak lift at one place.

## The assembly

The proof runs through three reductions, from the outside in.

1. **Rank.** `cuspidalCyclicLiftSpectralComparisonRankReduction` (module
   `Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReduction`) proves
   `CuspidalCyclicLiftSpectralComparisonRankReductionStatement`: the positive-rank comparison
   `CuspidalCyclicLiftSpectralComparisonPositiveRankStatement` implies the full statement. The
   case `r = 0` is proved there directly through the norm pullback of the central character.
2. **Degree.** `cuspidalCyclicLiftSpectralComparisonDegreeReduction` (module
   `Langlands.TraceFormula.CuspidalCyclicLiftDegreeOne`) proves
   `CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement`: twisted local integrability
   `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityStatement.{u, u, u}` and the
   higher-degree comparison `CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement` (the
   positive-rank comparison with `l ≠ 1`) imply the positive-rank comparison. Twisted local
   integrability is supplied by `Langlands.BaseChange.twistedCharacterLocalIntegrability`
   (module `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`).
3. **Higher degree.** `cuspidalCyclicLiftSpectralComparisonHigherDegreeReduction` (module
   `Langlands.TraceFormula.CuspidalCyclicLiftHigherDegree`) proves
   `CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement`. Three premises imply
   the higher-degree comparison: the σ-stable weak lift, the descent trace identity
   `CyclicStableCuspidalDescentTraceIdentityStatement.{u, u, uV, uW}`, and the equality of local
   traces on a weak base-change fibre,
   `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement.{u, u, uV, uW}`.

The two trace premises of step 3 come from the Library as follows.

- **Fibre traces.** `Langlands.Automorphic.Unramified.weakBaseChangeFiberNormTraceReduction`
  (module `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceReduction`) derives
  `WeakBaseChangeFiberNormTraceStatement` from the description of the fibre of norm-trivial
  twists, `Langlands.Automorphic.Unramified.cyclicCuspidalFiber` (module
  `Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof`). The term `hFib` is this
  application.
- **Descent trace identity.** `cyclicStableCuspidalDescentTraceIdentity_of_reduction` (module
  `Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityReduction`) proves
  `CyclicStableCuspidalDescentTraceIdentityReductionStatement`. It derives the descent trace
  identity from three facts: the stable spectral comparison in the descent direction,
  `cyclicStableCuspidalSpectralComparison` (module
  `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonProof`); the fibre traces
  `hFib`; and the nonvanishing of twisted traces on regular tests,
  `Langlands.BaseChange.twistedTraceRegularNonvanishing` (module
  `Langlands.BaseChange.TwistedTraceRegularNonvanishing`). The term `hDesc` is this
  application.

The σ-stable weak lift comes from the gluing reduction `cuspidalCyclicStableWeakLiftReduction`
(module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReduction`), which proves
`CuspidalCyclicStableWeakLiftReductionStatement`. It is applied to two facts. The first is
Euler constituent recovery, the third conjunct of the cuspidal spectral rigidity
`Langlands.Automorphic.Unramified.cuspidalSpectralRigidity.{u, uW}` (module
`Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof`). The second is the weak lift
at one finite place, `CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW}`, proved by
`cuspidalCyclicStableWeakLiftAtPlace` (module
`Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceProof`).

## Universes

All fields are in `Type u`. In the descent and fibre statements both field universes are
therefore `u`, and the representation universes are `uV` (below) and `uW` (above). Twisted
local integrability and twisted trace nonvanishing are used at `{u, u, u}`, since the
completions, the algebras `K_v ⊗_K L` and the fields all live in `Type u`.
