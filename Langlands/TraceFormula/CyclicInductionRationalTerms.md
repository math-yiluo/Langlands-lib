# Rational orbital terms for cyclic induction

For a regular semisimple induced class, `inductionNormOneCentralizerEquiv`
identifies norm-one centralizers and their rational subgroups. The determinant
of an induced element is a norm, so the determinant character is trivial on
the target centralizer and on all its rational conjugates.

The proof transports the centralizer measure using
`exists_twistedGeometricMeasures_map`, which leaves the rational covolume equal
on the two sides. After applying matching with the transported measure,
`weightedOrbitalTerm_eq_of_rationalConj` passes to any rational conjugate and
any compatible measures there. This is the measure and rational-conjugacy step
in the global orbital comparison of Henniart–Herb, §7.7.
