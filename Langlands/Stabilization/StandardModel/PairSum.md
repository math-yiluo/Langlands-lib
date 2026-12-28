# Interchanging commuting-pair sums

`CommutingPair.Enumeration.interchange` proves the elliptic double count
in the argument of Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8, Lemma 8.3, p. 59, allowing disconnected centralizers and
two arbitrary components of the same group.

Let $H=G^0$, $S=Hr$ and $U=Hu$. On the first side choose representatives
$s$ of $H$-orbits in $S$ with $Z(C_G(s))$ finite. For each, choose the
elliptic representatives of $C_G(s)\cap U$ under $C_G(s)^0$. The reverse
side makes independent choices with $S,U$ exchanged. Such finite lists
exist for reductive $G$ by `CommutingPair.reps` and
`ComponentTransversal.enumerations`. With the recursive constants of
`ConnectedTransversal`, the identity is

$$\sum_s\frac{e(C_G(s)\cap U)}{|\pi_0(C_H(s))|}
 =\sum_t\frac{e(C_G(t)\cap S)}{|\pi_0(C_H(t))|}.$$

Apply `row` for each first representative. Distinct first representatives
have disjoint sets of simultaneous orbits by uniqueness. For any contributing
pair, first move its first coordinate to the chosen representative by
$H$-conjugation. Then conjugate its second coordinate by the identity
component of the full centralizer. This proves that the lists cover all
contributing labels. Interchanging the coordinates preserves ellipticity
by `elliptic_swap`, hence preserves the condition for inclusion in the
reverse sum. It also preserves the joint stabilizer and therefore the
weight. The two finite sums are equal by this bijection. This step concerns
the elliptic sums and makes no assertion yet about the analogous Weyl sums.
