# Evaluating ideles at every embedding

For a number field $E$ over $F$ put $\Gamma=\operatorname{Aut}_F(E)$ and
$\Omega=\operatorname{Hom}(E,\mathbb C)$. This module constructs the
coefficient maps used in the scalar splitting for relative approximation.

The action $i s=i\circ s$ on $\Omega$ is free by injectivity of $i$.
`exists_pos` chooses a representative of every orbit and recovers the unique
group element taking that representative to each point. `Arch.idx` supplies
these coordinates to the contraction of `ApproximationCycles`. In particular,
conjugate embeddings over a complex place occur as two indices.

`Arch.eval` extends $i$ continuously to the infinite adele ring using the
completion at its place and conjugating the chosen embedding if necessary.
Density of the diagonal copy of $E$ in the infinite adele ring proves
compatibility with conjugation and with the action of $\Gamma$. In particular
`Arch.infinity` maps ideles equivariantly to $(\mathbb C^\times)^\Omega$.
Equality of these images implies equality of the infinite adele coordinates
by injectivity of each completion embedding. The principal idele map
`Arch.principal` is equivariant by compatibility of the adelic action with
the diagonal embedding.

Given $f\colon\Omega\to\mathbb C^\times$ satisfying
$f(\bar i)=\overline{f(i)}$, `Arch.exists_idele` realizes $f$ by an idele
with finite part one. At a real place the prescribed value lies in the real
line. At a complex place the completion embedding is onto $\mathbb C$, and
the conjugacy condition gives the value at the other embedding.

In particular, for arbitrary $f$, `Arch.norm` realizes
$N(f)(i)=f(i)\overline{f(\bar i)}$ in this way. Its multiplicativity and
equivariance follow by comparing the infinite coordinates and the finite
part separately. This construction supplies the norm map in the splitting,
without imposing any condition on the finite places of the input cycle.
