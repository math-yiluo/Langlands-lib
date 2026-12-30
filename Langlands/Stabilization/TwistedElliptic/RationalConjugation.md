# Conjugation of rational elliptic representatives

Suppose $q=x^{-1}p\theta(x)$ for $x\in G(F)$. Write $I_r$ for the stable
centralizer of $r$ and $C_r$ for its full centralizer. This module applies
`StableConjugacyProof` and `StableIndexCount` to rational conjugation, then
compares the orbital integrals of `RationalExpansion` given the comparison
of the measures on $I_q$ and $I_p$.

## Centralizers and the rational index

The geometric point associated to $x$ has trivial Galois boundary. It is thus
a stable transporter. The transport identity on every scheme over the
algebraic closure identifies the image of $I_q$ under $\operatorname{Int}(x)$
with $I_p$ after base change. To see this on an arbitrary test point, write
it as a conjugate using the inverse inner automorphism. The geometric point
of $x$ restricts to the constant point on that test scheme. The equality of
the two subgroup functors descends by fpqc reflection. Since both inclusions
are closed subgroup embeddings, equality of their ranges yields `stableIso`,
an isomorphism $I_q\simeq I_p$ compatible with the ambient conjugation.

For `index`, the geometric membership criteria for rational points give
$\operatorname{Int}(x): C_q(F)\simeq C_p(F)$ carrying $I_q(F)$ onto $I_p(F)$.
The induced bijection from $I_q(F)\backslash C_q(F)$ to
$I_p(F)\backslash C_p(F)$ identifies the cardinalities in `iota`.

## The map of orbits

Write $[a]_r$ for the coset $I_r(\mathbb A_F)a$, using the image of the
stable centralizer in $G(\mathbb A_F)$.
Conjugation identifies the two images. The ambient Haar measure is invariant
under conjugation because the adelic group is unimodular. Given the pushforward
identity for the stable centralizer measures, `orbitMeasure_map` transports
the quotient integration formula, and uniqueness identifies the quotient
measures. Following this map by right translation by $x$ gives the
measure-preserving equivalence

$$
 [a]_q \longmapsto [xax^{-1}]_p \longmapsto [xa]_p .
$$

Triviality of the character on the stable image is invariant under conjugation.
If it fails, the two orbital integrals vanish by definition. If it holds, the
integrand on either quotient can be computed using any representative. Indeed,
the representative selected by `Quotient.out` differs from the given one by
left multiplication by a stable element. This leaves both the twisted endpoint
and the character unchanged. For the displayed equivalence we have

$$
 (xa)^{-1}p\theta(xa)=a^{-1}q\theta(a),\qquad \omega(xa)=\omega(a),
$$

where the second identity uses triviality on rational points. Thus the
integrands agree pointwise after transport. `integral_map_equiv` applies to
arbitrary functions, so the proof of `orbital` needs no measurability or
integrability assumption on the test function.
