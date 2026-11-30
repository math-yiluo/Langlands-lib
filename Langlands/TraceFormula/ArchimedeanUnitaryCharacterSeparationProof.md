# Separation of archimedean unitary characters

`archimedeanUnitaryCharacterSeparation` proves
`ArchimedeanUnitaryCharacterSeparationStatement` in the four independent
universes of the number field, the index type, the summand Hilbert spaces and the
target Hilbert space.

The proof applies `archimedeanUnitaryTraceClass` (module
`Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof`) twice: once in the
universe of the summand Hilbert spaces and once in the universe of the target
Hilbert space. Each instance says that every smooth compactly supported test has a
trace-class integrated operator in an irreducible unitary representation. The two
instances are the hypotheses of `archimedeanUnitaryCharacterSeparation_of_traceClass`
(module `Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationReduction`).
That theorem gives the sum of the coefficients over the summands unitarily
equivalent to the target, and the occurrence of the target's class when the target
coefficient is nonzero.

The reduction carries out the Hilbert-sum domination argument in the remark in
the proof of Jacquet–Langlands, *Automorphic Forms on GL(2)*, Chapter 3, §16,
Lemma 16.1.1, p. 261 (PDF p. 265).
