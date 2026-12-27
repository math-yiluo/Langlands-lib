# Reduction of the adelic comparison to triviality of geometric adelic torsors

`AdelicComparisonReductionStatement` says that
[`GeomAdelicTorsorStatement`](GeomAdelicTorsor.md) implies
[`AdelicComparisonStatement`](AdelicCosetComparison.md) in the same universe.
The antecedent concerns connected reductive stabilizers over the geometric
adeles $B=\bar F\otimes_F\mathbb A_F$. The conclusion concerns every
`AdelicPair` for a torus resolution, including pairs whose original
stabilizer $I$ is disconnected.

The implication comes from descent in the presentation of the homogeneous
space in [`AdelicCosets`](AdelicCosets.md). The enlargement replaces a local
$I$-coset by an $A$-coset in $H$, where $A$ is connected reductive. The
antecedent supplies a representative over $B$ for that coset. Its class is
Galois invariant by compatibility with pullback. Conversely a fixed class
cuts out a Galois invariant coset after pullback along $G\to H$, and descent
recovers the original adelic point. The comparison specifies the representatives
on all test schemes over $B$.
