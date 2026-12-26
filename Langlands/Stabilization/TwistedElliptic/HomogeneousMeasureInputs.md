# Inputs for the Tamagawa measure on the adelic homogeneous space

`HomogeneousMeasureStatement` asks for the measure of Labesse (2001), §3.3,
p. 428, on the adelic cosets \(H^0(\mathbb A_F, I\backslash G)\) of the stable
centralizer \(I\) of a quasi-semisimple rational point. This measure enters
the first integral of Labesse (2004), §V.2, p. 524. `HomogeneousMeasure.lean`
computes it through a torus resolution and a connected enlargement
\(A\subset H\) with \(A\backslash H\simeq I\backslash G\). This file states
two more inputs of that computation and a conditional statement that derives
`HomogeneousMeasureStatement` from them and four other statements. It
contains no proofs.

## Countably many orbits

`OrbitCountabilityStatement`: in every torus resolution and connected
enlargement, countably many invariant representatives \(x\) have the
following property. Every Galois-fixed class of geometric adelic cosets of
\(A\) in \(H\) (`AdelicPair.Fixed`) is the class of \(xg\) for one of them and
some \(g\in H(\mathbb A_F)\).

Mathematically, the orbits of \(H(\mathbb A_F)\) on
\(H^0(\mathbb A_F, A\backslash H)\) inject into \(H^1(\mathbb A_F, A)\) by the
exact sequence of the quotient. Here ordinary adelic cohomology is the
restricted product of the finite pointed sets \(H^1(F_v, A)\) with respect
to the images of \(H^1(\mathcal O_v,\mathcal A)\) for an integral model
\(\mathcal A\) away from finitely many places. At almost all places the
model is smooth with connected special fibre. Lang's theorem over the
residue field and smooth lifting then make the integral image a singleton.
Thus each tuple is distinguished outside a finite set of places. There are
countably many such finite sets and only finitely many choices of tuple for
each. Choosing one representative per orbit gives the countable cover that
`AdelicPair.Measures` requires via the comparison bijection.
`HomogeneousMeasure.md` explains why a countable cover suffices by describing
the measure on each orbit independently of its representative.

## Independence of the enlargement

`EnlargementIndependenceStatement`: if a topology and measure are computed
(`AdelicPair.Measures`) in one torus resolution and connected enlargement,
they are computed in every other one.

Labesse (2001), p. 428, defines the measure on
\(H^0(\mathbb A_F, I\backslash G)\) without choosing an enlargement. One
integrates over the fibres \(I_\eta(\mathbb A_F)\backslash G(\mathbb A_F)\)
with the quotient of the Tamagawa measures of \(G\) and \(I_\eta\), and then
over the set \(D(I,G;\mathbb A_F)\) with its Tamagawa measure. The
computation in `AdelicPair.Measures` uses instead the connected Tamagawa
measure of \(H\), the transported measures on the stabilizers and counting
measure on the orbits of \(H(\mathbb A_F)\). The statement says that this
computation does not depend on the resolution and the enlargement.
Mathematically it follows once each computation is shown to give Labesse's
measure. That is a comparison of Tamagawa measures under passage to a
connected enlargement.

Within one enlargement no such input is needed. There the orbit charts
determine the topology, and the Weil formula determines the measure on each
orbit once the connected Tamagawa measure and the transported stabilizer
measures are unique. The statement is needed only to pass between two
enlargements.

## The conditional statement

`HomogeneousMeasureReductionStatement` says that `HomogeneousMeasureStatement`
follows from six statements:

1. `TorusResolutionStatement`: a torus resolution exists.
2. `AdelicCosetStatement`: every resolution has a connected enlargement, and
   every enlargement compares adelic cosets with Galois-fixed geometric cosets
   (`AdelicPair.Comparison`).
3. `AdelicTransportStatement`: the stabilizers are closed, and there is a
   unique transported family of stabilizer measures.
4. `ConnectedTamagawaStatement`: a connected reductive group has a unique
   connected Tamagawa measure.
5. `OrbitCountabilityStatement`.
6. `EnlargementIndependenceStatement`.
