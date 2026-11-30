# Matching through finite product decompositions

`splitOrbital_matching` compares twisted orbital integrals on two groups
each decomposed into finitely many factors and a complement with a unit
indicator. Its inputs include compatible local matching, equal ambient
unit masses in the complements, and centralizer boxes whose corresponding
finite factors have equal positive finite masses. Suppose the supplied
full centralizer masses on the boxes are in ratio `s`, and the ambient
Haar measures are `κ` and `κ'` times the chosen product measures. Then
`s κ'` times the first orbital integral equals `κ` times the second.

The proof constructs local compatible measures using
`compatibleMeasureExists` and forms their product by
`splitTwistedOrbital_product`. The supplied centralizer measures are
`d` and `d'` times the constructed product measures by Haar uniqueness.
`IsCompatible.smul_eq_smul` yields the corresponding quotient scalings.
If `a` and `a'` are the centralizer unit masses of the two complementary
factors, evaluation on the boxes gives `d a = s d' a'` after cancellation
of the common finite-factor box mass. The product of local orbital
integrals is common as well, and the unit-indicator formulas then give
the claimed comparison. This is a finite-set measure calculation for
the local-to-global orbital products of Henniart–Lemaire, II.6.2–II.6.6.
[Finite product formula](PiTwistedOrbitalProduct.md)
[Scaling compatible measures](../Analysis/Local/QuotientCompatibleScaling.md)
