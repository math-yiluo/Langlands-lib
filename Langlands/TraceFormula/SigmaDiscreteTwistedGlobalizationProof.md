# Twisted globalization of a σ-discrete series (proof)

Module `Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationProof`, namespace
`Langlands.TraceFormula`.

- `sigmaDiscreteTwistedGlobalization` proves
  `Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationStatement.{uF, uE, uR, uW}` at all
  four universe parameters, with no added hypothesis.
  [Statement](SigmaDiscreteTwistedGlobalizationStatement.md)

## The result

Let `E/F` be a cyclic extension of number fields of degree `l` with generator `σ`, in which every
infinite place of `F` splits completely. Let `v` be a finite place of `F` with a single place `w`
of `E` above it, and let `v₁, v₂, v₃` be three distinct finite places of `F`, different from `v`,
that split completely in `E`. Then every `σ`-discrete series `ρ` of
`GL_n(F_v ⊗_F E) ≅ GL_n(E_w)` (`n = r + 1`) is isomorphic to the component at `w` of a cuspidal
automorphic representation `Π` of `GL_n(𝔸_E)` with unitary central character, isomorphic to its
`σ`-conjugate, whose components at all places above `v₁` and above `v₂` are supercuspidal.

This is the twisted globalization step in the global proof of descent for `σ`-discrete series in
Henniart–Lemaire 2011, II.6.16 (printed pp. 131–132), with split auxiliary places as in
Arthur–Clozel 1989, Chapter 1, Lemma 2.5 (printed pp. 13–15) and §6.3 (b) (printed pp. 54–57).
The Markdown of the statement gives the exact formulation, its setting and its provenance.

## The proof

The proof applies `Langlands.TraceFormula.sigmaDiscreteTwistedGlobalizationReduction` (module
`Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationReduction`). It proves

`SigmaEllipticTwistedTraceGlobalizationStatement.{uF, uE, uR, uW} →
TwistedCuspidalPseudoCoefficientExistenceStatement.{uF, max uF uE, uR} →
GenericSigmaEllipticDiscreteStatement.{uF, max uF uE, uE} →
SigmaDiscreteTwistedGlobalizationStatement.{uF, uE, uR, uW}`.

The reduction takes for the test function at `v` a twisted pseudo-coefficient of `ρ` whose
`σ`-orbital integrals vanish off the `σ`-elliptic set. The global statement then gives a
`σ`-stable cusp whose component at `w` has central character that of `ρ` and nonzero twisted
trace at it. That component is generic, hence `σ`-discrete, and the separation property of the
pseudo-coefficient makes it isomorphic to `ρ`. The reduction's Markdown gives the details. The
proof supplies its three premises from the Library as follows.

1. **Global step.** `Langlands.TraceFormula.sigmaEllipticTwistedTraceGlobalization` (module
   `Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationProof`) proves
   `SigmaEllipticTwistedTraceGlobalizationStatement` at `{uF, uE, uR, uW}`.
2. **Twisted pseudo-coefficients** (Henniart–Lemaire 2011, II.5.13–II.5.14; Arthur–Clozel
   1989, Chapter 1, Corollary 2.10 and Lemma 2.12). Everything here is at the universes
   `{uF, max uF uE, uR}` of the local field `F_v`, the algebra `F_v ⊗_F E` and the space of `ρ`.
   - `Langlands.BaseChange.twistedJacquetTraceRealization` proves the Jacquet trace realization
     for `GL_n` (Rogawski 1988, Proposition 7.1).
     `Langlands.BaseChange.TwistedLeviPaleyWiener.twistedLeviJacquetTraceRealization_of_single`
     turns it into the relative form on Levi products,
     `TwistedLeviJacquetTraceRealizationStatement`.
   - `Langlands.BaseChange.TwistedLeviPaleyWiener.twistedLeviJacquetMackey` proves the Mackey
     relations on Levi products, `TwistedLeviJacquetMackeyStatement` (Rogawski 1988, Lemma 8.2
     and §9).
   - From these two, `twistedLeviJacquetDescent_of_prerequisites` gives the Jacquet descent
     identity `TwistedLeviJacquetDescentStatement`. From the same two,
     `twistedLeviDiscretePaleyWiener_of_jacquet_prerequisites` gives the discrete case
     `TwistedLeviDiscretePaleyWienerStatement` (Rogawski 1988, Propositions 9.1 and 10.1).
     `twistedTracePaleyWiener_of_jacquetDescent_discrete` (all in the namespace
     `Langlands.BaseChange.TwistedLeviPaleyWiener`) combines them into the twisted trace
     Paley–Wiener theorem `Langlands.BaseChange.TwistedTracePaleyWienerStatement` (Rogawski
     1988, Proposition 11.2; Henniart–Lemaire 2011, II.5.7).
   - `Langlands.BaseChange.twistedCuspidalPseudoCoefficientExistenceReduction` turns the twisted
     trace Paley–Wiener theorem into
     `Langlands.BaseChange.TwistedCuspidalPseudoCoefficientExistenceStatement`. Its other two
     premises are also proved. `Langlands.BaseChange.properInducedVanishingOrbital` shows that a
     test function whose twisted traces vanish on the irreducible representations induced from
     proper standard Levi subgroups has vanishing `σ`-orbital integrals off the `σ`-elliptic set.
     The other is the local integrability of twisted characters,
     and the proved local integrability of twisted characters,
     `Langlands.BaseChange.twistedCharacterLocalIntegrability`.
3. **Generic σ-elliptic representations are σ-discrete** (Henniart–Lemaire 2011, II.5.8 and
   II.5.15; Arthur–Clozel 1989, Chapter 1, Lemma 2.11).
   `Langlands.BaseChange.genericSigmaEllipticDiscrete` (module
   `Langlands.BaseChange.GenericSigmaEllipticDiscreteProof`) proves
   `GenericSigmaEllipticDiscreteStatement` at `{uF, max uF uE, uE}`: the component at `w` of a
   spectral presentation of a cusp over `E` has its space in `Type uE`.

The proof term is the reduction applied to these three proofs. The statements named above all
have independent universe parameters, so each premise is used at exactly the universes required
by the reduction.

## Sources

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.5.7–II.5.15 and II.6.16.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120 (1989), Chapter 1, Lemmas 2.5, 2.11, 2.12,
  Corollary 2.10 and §6.3.
- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc. 309
  (1988), 215–229, Propositions 7.1, 9.1, 10.1 and 11.2 and Lemma 8.2.

The bibliographic details and page references of each premise are in the Markdown of its
statement and proof modules named above.
