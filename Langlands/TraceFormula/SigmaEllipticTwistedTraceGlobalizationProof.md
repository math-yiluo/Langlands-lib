# Twisted trace globalization with fixed central character (proof)

Module `Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationProof`, namespace
`Langlands.TraceFormula`.

- `sigmaEllipticTwistedTraceGlobalization` proves
  `Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationStatement.{uF, uE, uR, uW}` at
  all four universe parameters, with no added hypothesis.

The statement (module `Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationStatement`)
is the global trace-formula step in the twisted globalization of a `σ`-discrete series of
Henniart–Lemaire 2011, II.6.16 (printed pp. 131–132), with split auxiliary places as in
Arthur–Clozel 1989, Chapter 1, Lemma 2.5 (printed pp. 13–15) and §6.3 (printed pp. 54–57). Given a
unitary character `χ` of the centre of `GL_n(F_v ⊗_F E)` and a test function `φ` whose twisted
trace is nonzero on some `σ`-stable irreducible admissible representation with central character
`χ`, it produces a `σ`-stable cuspidal automorphic representation `Π` of `GL_n(𝔸_E)` with
unitary central character, supercuspidal at the places above `v₁` and `v₂`, whose component
`Π_w` is irreducible, admissible, has central character `χ` and has nonzero twisted trace at `φ`.

## The proof

The proof is one application of an implication between two Library propositions:

1. `Langlands.TraceFormula.sigmaEllipticTwistedTraceCentralCharacterReduction` (module
   `Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction`) proves
   `SigmaTwistedTraceGlobalizationStatement → SigmaEllipticTwistedTraceGlobalizationStatement` at
   the same universes. Its premise asks for the same cusp without fixing the central character of
   `Π_w` and without a condition on orbital integrals. The reduction fixes the central character
   by a finite weighted average of determinant-degree slices of `φ` over the degree-zero centre,
   followed by a discrete Fourier inversion over `ℤ/n` that selects a unitary unramified twist
   `‖det‖^{s}` (`Re s = 0`); that twist is `Aut(E/F)`-invariant and preserves `σ`-stability,
   supercuspidality above `v₁` and `v₂`, irreducibility and admissibility at `w`. Its Markdown
   gives the details.
2. `Langlands.TraceFormula.sigmaTwistedTraceGlobalization` (module
   `Langlands.TraceFormula.SigmaTwistedTraceGlobalizationProof`) proves
   `Langlands.TraceFormula.SigmaTwistedTraceGlobalizationStatement` at all four universes. It
   builds a global test function on `Res_{E/F} GL_n(𝔸_F)` that is the given `φ` at `v`,
   supercuspidal-detecting at `v₁` and `v₂`, and adapted to the split place `v₃`, whose twisted
   trace on the cuspidal spectrum is nonzero, and extracts from the twisted trace formula a
   `σ`-stable cusp with the required local components. Its Markdown gives the details.

The theorem is the first applied to the second. The hypothesis
`SigmaOrbitalIntegralsVanishOffElliptic` of the statement is not used by the proof: the reduction
does not use it, and the premise does not contain it.

## Provenance

The statement is derived content of the Library, adapted from the sources cited above; see the
Markdown of `Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationStatement`. The proof
here follows the Library's own route (fixing the central character after the trace formula on the
quotient without central character), which differs from the sources: they fix the global central
character from the start, in the fixed-character cuspidal spectrum.
