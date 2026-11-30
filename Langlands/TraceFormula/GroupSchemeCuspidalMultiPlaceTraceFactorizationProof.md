# Simultaneous finite-place and archimedean trace factorization

`Langlands.TraceFormula.groupSchemeCuspidalMultiPlaceTraceFactorization` proves
`GroupSchemeCuspidalMultiPlaceTraceFactorizationStatement.{u}`. The carriers of all
local models lie in the universe of the number field.

Restrict the adelic right action to the given complete irreducible cuspidal summand.
The theorem `groupSchemeCuspidalLocalOccurrence` supplies the algebraic factors and
their maps to the summand. The closure of an admissible irreducible occurrence is
irreducible in the Hilbert topology. Its integrated Schwartz–Bruhat operators have
finite-dimensional range, with trace equal to the algebraic distribution character.
Finite-place isotypy follows from `IsotypicTrace.isotypic_of_occurrence`.

For the archimedean component use the compactness of cuspidal convolutions and the
product decomposition into infinite and finite adelic points. The compactness lemma is
the private theorem `isCompactOperator_fullAEL2CuspidalIntegratedAction` of the module
`Langlands.TraceFormula.GroupSchemeCuspidalLocalOccurrenceProof`, which this file reaches
through Lean's `open private` command. The compact product criterion
`Langlands.Analysis.compactProductOccurrence` produces a closed nonzero irreducible
archimedean subspace. The local
realization is its isometric inclusion into the cuspidal space. The bounded intertwiner
ranges are total by irreducibility of the full adelic action, and unitary Schur applied
to a nonzero contraction gives archimedean isotypy. Continuity of the orbit maps and
unitarity give joint continuity. Second countability gives the stated measurability.

Normalize the Haar measure on the common kernel of the selected projections. The
adelic product weight then integrates to the product of the local integrated operators
with the kernel operator. On each local Hilbert model, a fixed projection extracts the
multiplicity trace by rank-one compression
(`Langlands.Analysis.OperatorIdeals.isotypicTraceCompression`). Finite iteration gives the stated character
product, with the complementary functional obtained from the product of the fixed
projections and the kernel operator. This argument applies to zero local operators and
to nonzero operators with zero trace.

The proof uses the compact-convolution route of Getz–Hahn, *An Introduction to
Automorphic Representations* (2024), Lemma 9.3.1 and Corollary 9.3.2, printed p. 247
(PDF p. 259, source `getz-hahn-2024-automorphic-representations`), and the isotypic
multiplicity calculation behind Folland, *A Course in Abstract Harmonic Analysis*,
2nd ed. (2015), Theorems 3.5, 7.11 and 7.17
(source `folland-2015-abstract-harmonic-analysis-second`). It uses the target's
trace-class hypothesis on the archimedean test operator.
