# Reduction to the Weyl sums on centralizers

`WeylExchange.reduce` implements the induction behind Arthur, *Unipotent
Automorphic Representations: Global Motivation*, §8, Lemma 8.3, pp. 59–60,
with the union normalization of (8.1), p. 54. It assumes `TorusComparisonStatement`
and the Weyl identity `Exchange` below. The proof treats disconnected
centralizers directly and keeps their component orders.

Write $H=G^0$, $S=Hr$, $K_x=C_G(x)$ and $A_x=C_H(x)$. For a union $U$ of
components of a reductive group $K$, `average K U` is the Weyl sum divided
by the size of the Weyl group of $K^0$. The definition chooses fibres and
returns zero if they do not exist. `realize` and `average_eq` prove existence
and choice independence on this domain.

For each of $S$ and $H$, take representatives of the $H$-classes of $x$
with $Z(K_x)$ finite. With $i$ denoting `average`, `Exchange` requires

$$\sum_{s\in S/\mathrm{Ad}(H)}\frac{i(K_s,K_s\cap H)}{|\pi_0(A_s)|}
 =\sum_{t\in H/\mathrm{Ad}(H)}\frac{i(K_t,K_t\cap S)}{|\pi_0(A_t)|},$$

where both sums use only these representatives. It is required when $H$
is non-toral, no element of $S$ centralizes $H$, and the subgroup of $Z(H)$
fixed by $r$ is finite. This is a remaining hypothesis of the reduction.

The induction parameter `rank` is the dimension of the complex linear span
of the matrices of $H$. If $x$ does not commute with $H$, all matrices in
$K_x^0$ commute with $x$ and the dimension strictly decreases by
`SigmaRecursion.span_lt_of_cent_ne`. `lower` then uses the inductive
component comparisons for $K_x$ and additivity over the section. It also
handles an empty section directly by additivity. All terms on the left are
therefore equal to their elliptic counterparts.

On the right the only remaining terms have $t$ centralizing $H$ and
commuting with $r$. `PairDiagonal.transfer` shows that each difference
before division by the component order is the original difference
$i(S)-e(S)$. The coefficient of this difference in the sum is positive
because the identity occurs and all component orders are finite and nonzero.
The two elliptic sums are equal by `CommutingPair.Enumeration.interchange`.
Subtracting this identity from `Exchange` proves the desired equality.

`step` handles the other cases by the torus comparison, vanishing for
infinite fixed center and the inner component formula. `law` carries out
the induction for every component. The final reduction uses the proven
enumerations, central quotient realizations, quotient law, additivity and
uniqueness to obtain `SigmaStatement` under the two stated hypotheses.
