# Signed weights for an ordered pair of chambers

Arthur, *A stable trace formula I*, §3, p. 42 uses the radical of $P$ and
that of the opposite of $Q$ in $\rho_{Q\mid P}$. This module derives the
corresponding index formula for the products used in (3.7)–(3.8). The input
$W$ indexes one weight per direction of the reference chamber. The first test
at a weight is taken on the **opposite** radical of that chamber. $A$ is the
active subset for the Levi subsystem. Chambers are encoded by the directions
where they agree with the reference chamber, with membership outside $A$
irrelevant.

`Chamber.signed` takes two copies of $W$. The `true` copy uses the first test,
the `false` copy its inverse. `oppositeSide A Q` selects the first copy exactly
where the direction belongs to $Q$. `pairIndices W A Q P` intersects that
selection with `oppositeSide A (A \ P)`, which selects the radical of $P$.
`pairL` multiplies the functions or their reflections on these indices.
`Satake.Products.signed` proves the Euler product interpretation on both copies
under star compatibility and unitarity.

The intersection is empty when $P=Q$, giving `pairL_same`. When $P$ and $Q$
are complementary on $A$, projection to the direction gives a bijection with
$A$, with inverse choosing the sign by membership in $Q$. `pairL_opposite`
then identifies the product with the chamber value. `pairFamily_eq` applies
this at zero and one and at both shifts in `pairFamily`. `Satake.pair_limit`
follows from `weight_limit` under the same finite order and regularity
hypotheses. These product identities alone do not identify the spans of the
selected spaces with particular matrix subgroups.
