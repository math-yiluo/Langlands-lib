# The stabilizer denominator in the Weyl sum

`WeylRestriction.contribution` expands a single term on the right of
`WeylExchange.Exchange`. It is the normalizer counting step in the argument
of Arthur, *Unipotent Automorphic Representations: Global Motivation*, §8,
Lemma 8.5, pp. 62–63, allowing disconnected centralizers.

Fix a full Weyl fibre for $G$ with torus $T$ and representatives $n_w$.
For a finite-order $t\in T$, write $K=C_G(t)$ and $A=C_{G^0}(t)$.
The denominator in the union weight for $K$ counts the Weyl group of
$K^0=A^0$. Multiplying by $|\pi_0(A)|$ gives the number of representatives
$n_w\in A$, precisely the stabilizer count for $t$ in the Weyl group of
$G^0$. Indeed `full_size` partitions any full fibre over a reductive group
by the component projection. Each part has the size of the identity fibre
by torus conjugacy. `size_change` transports this equality across groups
with the same identity component, and `denominator` applies it to $A$.

For $S=G^0r$, filter the original list by $n_w\in K\cap S$. Use the
original matrices and the positive roots restricted by $\alpha(t)=1$.
Sum the signed inverse absolute determinants for the regular matrices and
divide by the stabilizer count above. `expand` explicitly handles the empty
fibre. The resulting value is the union weight on $K\cap S$ divided by
$|\pi_0(A)|$ as required.
