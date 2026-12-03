# Proof of the simple trace formula for `GL_n` weighted by a character

`Langlands.TraceFormula.generalLinearSimpleWeightedTraceFormula.{u}` proves
`Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFormulaStatement.{u}` for
number fields `F : Type u`. The hypotheses on the test function, character and
measures are given in the [statement](GeneralLinearSimpleWeightedTraceFormulaStatement.md).

Write \(G_1=G(\mathbb A_F)^1\), \(\Gamma=G(F)\) inside \(G_1\), and \([G]\) for
the quotient by \(A^+G(F)\). Let \(R(f)\) be the integrated right action on
\(L^2([G])\), where \(f=f_1*f_2\), and let \(M\) be the supplied character
multiplier.

## Trace class and geometric data

`generalLinearSimpleTraceFormula` supplies integrability of \(f\), trace
class of \(R(f)\), and a finite family of pairwise nonconjugate rational
representatives. The family covers each rational class whose adelic orbit
meets the nonzero locus of the positive-factor average. Each representative
is regular elliptic at the given finite place. For every compatible
centralizer measure, the same theorem supplies finite covolume and
integrability of the unweighted orbit function. The trace ideal property
`isTraceClass_precomp` gives trace class of \(R(f)\circ M\).

The compactly supported convolution lemmas bundle \(f\) as a continuous
compactly supported function. `positiveQuotientTraceComparison` then gives
continuity and compact support of the normalized average
\[
 f^{1}(x)=\int_{A^+} f(ax)\,da,
\]
called `fOne` in the statement. Compactness of each rational centralizer
quotient and closedness of the corresponding orbit follow from
`generalLinearNormOne_compact_closed`. Applying
`exists_isCompact_twistedSupport` with the identity automorphism gives a compact
set \(D\subseteq G_1\) such that \(x\in\Gamma D\) whenever
\(f^{1}(x^{-1}\delta x)\ne 0\) for some \(\delta\in\Gamma\).

## Transport to the norm-one quotient

The quotient map \(j:\Gamma\backslash G_1\to [G]\) induced by inclusion is
the measure-preserving equivalence `positiveQuotientMeasurableEquiv`.
`MeasureTransport.l2Equiv` with scale one gives pullback \(U\) on \(L^2\).
The compatibility `positiveQuotientHomeomorph_rightTranslate` identifies
right translation by an adelic element \(g\) with right translation by its
norm-one projection \(p(g)\). The almost-everywhere pullback and translation
formulas therefore give \(U(\rho(g)\phi)=\pi(p(g))U\phi\), where \(\rho\) and
\(\pi\) are the two quotient actions.

In the integrated action the norm-one decomposition \(g=ax\) carries the
product of normalized positive Haar measure and norm-one Haar measure to
adelic Haar measure. Since \(p(ax)=x\), Fubini and integration of the scalar
factor give \(UR(f)=\pi(f^{1})U\). Pullback of the supplied
multiplier formula and its identity on quotient representatives show that
\(UMU^{-1}\) multiplies by the restriction \(\omega_1=\omega|_{G_1}\)
descended to \(\Gamma\backslash G_1\). This restriction is trivial on
\(\Gamma\) since the rational subgroup lies in \(A^+G(F)\).
`operatorTraceCyclicity` gives trace class of the transported composition and
equality of its trace with that of \(R(f)\circ M\).

## Evaluation and sources

Apply `abstractSimpleWeightedTraceFormula` to the transported composition
and the rational and measure data above. Its sum uses the positive weight
\(\omega_1(x)\) in `weightedOrbitalIntegral` and has a zero term for each
centralizer on which \(\omega_1\) is nontrivial. The diagonal kernel and
centralizer integration giving this weight are described in the
[abstract proof](AbstractSimpleWeightedProof.md). There, right translation by
a centralizer element \(c\) preserves the measure on the centralizer quotient
and multiplies the integrand by \(\omega_1(c)\). The character integral thus
vanishes whenever some \(c\) has \(\omega_1(c)\ne 1\).

- Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
  Theorem 18.2.5 (printed p. 479, PDF p. 486), and equations
  (18.19)–(18.21) (printed pp. 481–482, PDF pp. 488–489) give the relative
  formula and its geometric calculation. For the diagonal subgroup, the
  choice \(\chi(g,g)=\omega(g)^{-1}\) gives the weight \(\chi^{-1}=\omega\).
  Lemma 17.8.5 (printed p. 466, PDF p. 474) gives centralizer character
  cancellation. Corollary 18.4.1 (printed p. 485, PDF p. 492) is the
  unweighted specialization. Literature ID `getz-hahn-2024-automorphic-representations`,
  SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
- Henniart–Herb, *Automorphic induction for GL(n) (over local non-Archimedean
  fields)* (1995), §7.3 (printed pp. 163–165, PDF pp. 33–35) gives the
  analogue for a determinant character on a space with fixed central
  character. The proof weights the second kernel variable on printed p. 164.
  On printed p. 165, the substitution \(g\mapsto g_0g\) in the ambient
  integral, with \(g_0\) in the centralizer, gives vanishing when the character
  is nontrivial on the centralizer. Literature ID
  `henniart-herb-1995-induction`,
  SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
