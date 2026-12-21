# Character transport and the image Iwasawa compact

Write $a$ for the common transport of adelic points. The evaluation graphs of
the two realized actions lead to the character
$$
\chi(g) = \frac{\xi(g)\omega(g)}{\xi(a(g))}.
$$
The split-centre relation makes this character trivial on the ambient split
component. Both $g$ and $a(g)$ are norm one for rational $g$, and $\omega$
is trivial on rational points. The same computation on the second unipotent
radical uses vanishing of the character logarithm on a unipotent group and the
identification of the two radicals. These facts and continuity give `character`.

`imageCompact` maps the maximal compact $K$ along the ambient isomorphism.
The inverse adelic map comes from the inverse scheme map, so this is a
topological group isomorphism. Applying it to each $P K$ factorization supplies
the target Iwasawa decomposition for $a(K)$.

`form` applies the inducing-form pullback assertion with this compact and a
compatible Levi measure supplied by Iwasawa measure existence. The parabolic,
Levi and radical isomorphisms for pullback are the inverses of those for the
forward transport. This gives the inducing-form condition for
$W=(\chi v)\circ a^{-1}$ at $a(K)$.

`twist` compares $W_\lambda(a(g))$ with $\chi(g)v_{a^*\lambda}(g)$.
The transported factorization computes the target height. Naturality of the
character logarithm and the pairing give the formula for all parameters.
