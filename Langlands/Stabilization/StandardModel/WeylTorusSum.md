# A fixed-point sum for the connected component

`WeylTorusSum.fixed_sum` rewrites one side of `WeylExchange.Exchange`, in
the setting of Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8. This is a derived counting formula. Put $H=G^0$, fix a
maximal torus $T$ in $H$, and write $W_H=N_H(T)/T$. Let $R$ represent the
$H$-classes in $H$ whose full centralizer in $G$ has finite center. For
$r\in G$, `WeylExchange.sum G r R` equals

$$
\frac{1}{|W_H|}\sum_{w\in (N_G(T)\cap Hr)/T\,,\ \det(w-1)\ne0}
\frac{1}{|\det(w-1)|}\sum_{t\in T^w}\epsilon_{P_t}(w).
$$

Here $P_t$ consists of the chosen positive roots that are roots of the
connected centralizer of $t$, and $\epsilon$ is `rootSign`. Singular terms
are defined to be zero in `fixedWeight`.

`invariant` transports the centralizer component order and the Weyl average
together. `reindex` partitions a finite set of relevant points by conjugacy
class. If its multiplicity at each $t$ times $c(t)$ is a common nonzero $C$,
then the transversal sum is $1/C$ times the sum with weights $c(t)$.
The relevant points on $T$ form a finite set by the centralizer pattern
argument for the translate $1T$. They meet every class by torsion containment.
`NormalizerOrbit` gives $c(t)=|(W_H)_t|$ and $C=|W_H|$.

`expand` cancels $c(t)$ against the denominator in `WeylRestriction.contribution`.
Interchanging the two finite sums leaves a sum over relevant fixed points
for each Weyl representative in $Hr$. When $w-1$ has nonzero determinant,
all fixed points are relevant. Indeed, the center of the full centralizer
of $t$ commutes with $T$ and the representative of $w$. Its elements in any
one normalizer coset have pairwise ratios in the finite group $T^w$.
Finiteness of the Weyl set then forces finiteness of the center. This proves
the replacement by the entire fixed subgroup in `column`.
