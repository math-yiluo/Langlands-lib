# Tamagawa measure of the adelic homogeneous space

The first integral in Labesse (2004), §V.2, p. 524, is over
\(H^0(\mathbb A_F,I\backslash G)\). It uses the measure of Labesse
(2001), §3.3, p. 428. `CosetMeasure` packages a topology on `AdelicCoset`
with a measure on its Borel sets.

## Computing the measure

Use a connected enlargement \(A\subset H\) with
\(A\backslash H \simeq I\backslash G\). `AdelicPair.Measures` requires
the comparison of adelic cosets with invariant geometric cosets and a
countable cover by \(H(\mathbb A_F)\)-orbits. A representative \(x\)
with invariant coset gives the fibre
\[
  (x^{-1}Ax)(\mathbb A_F)\backslash H(\mathbb A_F).
\]
`project_mul` verifies that left multiplication by the actual adelic
stabilizer preserves projection to this fibre by the right coset relation.

`MeasuredFibre` identifies this quotient by an open embedding taking
the class of \(g\) to the coset presented by \(xg\). On each Borel
subset its image must have the quotient measure given by the Weil
formula `QuotientIntegration.IsCompatible`. The numerator is the
connected Tamagawa measure on \(H\). The denominator is the measure
on the stabilizer specified by `AdelicPair.IsTransport`.

The reason for requiring the full quotient measure on each open orbit
is the connectedness of \(A\). In this case the degree-one abelianized
cohomology has counting measure in the convention of Labesse (2001),
pp. 416–417 and 426. Restriction to the kernel and pullback by the
finite covering on p. 428 give counting measure on the orbit set.
The cover need only be countable since the condition specifies the
restriction on each orbit independently of its representative.
This use of counting measure is specific to the enlarged pair.

## Independence

`IsCosetTamagawa` means that some torus resolution and connected
enlargement give the prescribed topology and measure.
`HomogeneousMeasureStatement` asks for existence and uniqueness for
the stable centralizer of a quasi-semisimple rational point, and
compatibility with every such resolution and enlargement. It also
asks for a locally compact second countable Hausdorff topology, a regular
measure finite on compact sets and positive on nonempty open sets, and
measure-preserving homeomorphisms implementing each original right
translation.
