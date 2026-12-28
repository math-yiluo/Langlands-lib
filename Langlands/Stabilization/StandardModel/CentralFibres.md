# Counting classes in a central fibre

This module gives the group-theoretic and finite-sum arguments in
Arthur, *Unipotent Automorphic Representations: Global Motivation*,
§8, Lemma 8.2, pp. 56–57. Write $q:G\to H$ for a surjection with
central kernel $Z$. For $s\in G$ let $C$ be its centralizer and let
$N=q^{-1}(C_H(qs))$. On $N$ the commutator
$g\mapsto gsg^{-1}s^{-1}$ takes values in $Z$. Centrality makes it
a homomorphism with kernel $C$. Its image consists of the $z$ for
which $s$ is conjugate to $zs$.

Given $t$ with $qt$ conjugate to $qs$, lift a conjugating element
to obtain a single $z_0$ with $s$ conjugate to $z_0t$.
`fibre_size` shows that multiplication by $z_0$ bijects the commutator
image with all $z$ for which $s$ is conjugate to $zt$. This count
is $[N:C]$.

For $L\le C$ the two subgroup chains through $C$ and $LZ$ give

$$
  |Z|\,[C_H(qs):qL]
    =|L\cap Z|\,[C:L]\,[N:C].
$$

`index_relation` uses the second isomorphism theorem for $Z$ and $L$
and the index of the preimage of $qL$. `weighted_index` converts the
identity into the equality of weighted terms for $L=C^\circ$ when
the constant on $L$ is the constant on $qL$ divided by $|L\cap Z|$.
The calculation only cancels $|Z|$ and $[N:C]$, both positive for
a finite kernel.

Finally `sum_classes` counts triples consisting of a class upstairs,
a chosen lift of a class downstairs, and a central translate of this lift
in the upstairs class. For a fixed lift and translate, uniqueness upstairs
gives one term. For a fixed upstairs class, uniqueness downstairs and
`fibre_size` give $[N:C]$ terms. Cancelling $|Z|$ gives equality of the
two sums. The geometric hypotheses enter separately through the
class correspondences and the individual weight relation.
