# Orthogonal localization and the two-index coroot calculation

Let $F$ be a number field. For a nondegenerate scalar quadratic form $q$
in any positive dimension, `shaOrder_specialOrthogonal` proves

$$
\operatorname{Nat.card}(\operatorname{ShaOne}(G)) =
\operatorname{Nat.card}(\operatorname{Singular.DualCentreSha}(h_G))
$$

for the norm-one isometry group $G$ of $q$, with connected reductivity
$h_G$ given by `reductive_specialOrthogonal hq`.
`shaOrder_of_specialOrthogonal` permits any connected reductive $G$ with
an $F$-isomorphism to that model. The proof uses `LowRankOrder` up to
dimension three and `OddOrder` from dimension five on. The dimension-four
argument below works with the two separate root directions of the split
group and allows Galois action interchanging them.

## Coroots in rank two

The calculation uses the signed weights of `OrthogonalMatrix.TypeD`.
For distinct indices $a,b$, write $u=\pm e_a$ and $v=\pm e_b$. Both
$\alpha=u+v$ and $\beta=u-v$ are roots. Put
$n=\langle\beta,\alpha^\vee\rangle$. The reflection of $\beta$ is

$$
s_\alpha(\beta)=(1-n)u-(1+n)v.
$$

Every root coordinate lies between $-1$ and $1$ by the explicit root
set. Applying this at $a$ and $b$ gives $|1-n|\leq 1$ and $|1+n|\leq 1$,
so `pairing_flip_zero` gives $n=0$. Together with
$\langle\alpha,\alpha^\vee\rangle=2$ this forces the two indicated
coroot coordinates to equal the signs of $u$ and $v$. When the index
set has cardinality two these are all the coordinates, proving
`coroot_coordinates_two`.

`map_corootSpan_two` identifies the coroot span in coordinates with the
pair lattice. Every coroot has even coordinate sum, and each generator
$e_a+e_b$ or $e_a-e_b$ occurs among the coroots. The parity quotient
from `TypeDParityLattice` is therefore $\mathbb Z/2\mathbb Z$.
`orthogonalCorootQuotientEquiv` combines this calculation with
`OrthogonalMatrix.corootQuotientEquiv` in ranks at least three.

## Passage to the number field

`trivial_of_evenOrthogonalForm` uses only a geometric identification with
the identity component of the split even orthogonal group in rank at least
two. By `trivial_of_geometricCoroot`, the algebraic fundamental group
receives a surjection from the two-element quotient, so Galois acts
trivially. For a rational special orthogonal group in dimension four,
`evenOrthogonalIso` gives the required geometric identification.
`shaOrder_of_fourSpecialOrthogonal` then applies the trivial-action
criterion and the Hasse principle `hasse_of_specialOrthogonal`. This last
step uses the rational isomorphism in the hypothesis.
