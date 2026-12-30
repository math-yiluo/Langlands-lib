# Periodicity of the special κ-orbital integrals

The theorem `specialPeriodicity` proves `SpecialPeriodicityStatement`, the
additional periodicity input formulated in `SpecialPeriodicity` for the
character sum in the special comparison formula. It follows by applying
`Enlargement.Volume.periodic_of_classEdge` with the arithmetic theorem
`TorusResolution.finiteIndex_classEdge`.

For each test, use the common kernel of the characters with nonzero
orbital integral. Right translation in the enlarged inner group preserves
the volume. Small translations supported at finite places preserve the
sign and test value and multiply the class by a constant. The change of
variables puts that constant in the common kernel. Modulo the ambient
image these shifts cover the classes from a finite-place neighbourhood in
the degree-zero torus. The ambient image supplies the infinite directions.
Compact representatives modulo rational points and the positive real
factor give finite index on the torus. The arithmetic theorem passes this
index to the full class group.

The same argument applies to a fixed central average by comparing its
integrands pointwise. The reduction uses the special point and the volume
hypotheses and works without additional restrictions on the averaging
measure. In particular it gives both conclusions under the ellipticity,
quasi-semisimplicity, split regularity and Haar hypotheses of the statement.
