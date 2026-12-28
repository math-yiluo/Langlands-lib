# Discreteness and the companion summand

`CompanionDecompositionStatement` supplies the decomposition input to
`Langlands.Stabilization.StandardModel.FamilyLocalVanishingStatement`.
The companion term involves the ordinary
trace of a Siegel induction and its trace with a normalized intertwiner
$R$. See Arthur, *The Endoscopic Classification of Representations*,
§5.2, (5.2.11)–(5.2.12), pp. 267–268, and Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, v5, §6.2, (6.2.10),
p. 163. The difference of the two traces singles out the minus eigenspace.
The following Hilbert space criterion is a derived result for the test
spaces used here.

## Test action

Assume `HeckeNonzeroStatement`, the nonvanishing of the action of the
symmetric Hecke space on every nontrivial test representation under the
hypotheses below. Fix a number field, an affine group scheme, Hecke data
$D$, place symmetries $\sigma$, a product datum `D.ProductAt σ S` at a
finite set $S$, and Haar data on the adelic points. Require $D.X=\{1\}$
and `D.SeparatesIdentity σ`. The latter asks for continuous real
multipliers preserving the symmetric space that distinguish each
nonidentity element from the identity.

For **every** unitary `TestAction` on this space of tests, the closed span
of the irreducible closed invariant subspaces is the entire Hilbert space.
A test action includes joint continuity, vectorwise integration and the
trace-class property of every integrated operator. There is no further
finite-rank or separability hypothesis.

## Companion action

For a `CompanionAction` with unitary underlying action and bounded
commuting involution $R$, the space $\ker(R+1)$ admits an internal
orthogonal Hilbert sum of irreducible closed invariant subspaces. The
restricted group actions intertwine the inclusions into the original
induction. The index counts occurrences and can be lifted to universe
$\max(z,i)$ for action space universe $z$ and arbitrary $i$. This allows
an empty family when the kernel is zero. Self-adjointness of $R$ is
unnecessary for the assertion about this one eigenspace.

In the companion clause of `FamilyLocalVanishingStatement`, take $z=0$
and the index universe $i$ of the family. For the coordinate $b$, apply
`FamilyTraces.ComparisonPlaces` to $b$ and the empty finite set. It gives
a localization $K$ with $b\in K.U$. The target of `K.B` at this member
is a product datum over `K.S` for the required symmetric space. Together
with the trivial central subgroup, separation and unitarity hypotheses,
this yields a decomposition of type `Uᵥ.Decomposition.{0,i}`. The common
finite-dimensional range on bounded tests remains a separate condition.
