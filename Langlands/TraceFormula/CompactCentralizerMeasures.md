# Compatible orbital measures with unit rational centralizer covolume

`exists_unitCovolume_geometricMeasures` constructs the two compatible
quotient measures for an ordinary orbital term. The rational intersection
of the centralizer is discrete and cocompact. The compact quotient implies
right invariance of Haar measure on the centralizer by
`compactDiscreteQuotientHaarRightInvariant`. The compatible quotient by
the rational centralizer has finite positive mass because the quotient is
compact and the compatible measure is regular and nonzero.

Rescaling the centralizer Haar measure by the reciprocal of this mass
rescales its rational quotient measure by the same factor, by
`IsCompatible.smul_eq_smul`. The resulting rational covolume is one.
`compatibleMeasureExists` supplies the orbital quotient for the rescaled
centralizer measure and the original ambient measure.
