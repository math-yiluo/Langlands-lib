# Weights on a torus translate

This calculation prepares the sign comparison for the normalizer sum on a
translate in Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8. Work in the fixed torus chart $T$ used in `SliceSum`.
For a base point $t$ use labels $(a,\lambda)$, with $a$ a nonzero torus
weight and $\lambda$ an eigenvalue of $\operatorname{Ad}(t^{-1})$ on a
vector of that weight in the tangent space of $G^0$. The predicate `occurs`
requires a common nonzero vector. Each distinct label is counted once.
For torsion $t$ the labels form a finite set. There are finitely many
weights, and $t^k=1$ forces $\lambda^k=1$.

`weight` identifies the roots of the connected centralizer of $ty$.
The weight $a$ occurs there exactly when $(a,a(y))$ occurs at $t$.
Indeed, the tangent space of the connected centralizer is the fixed space
of $\operatorname{Ad}(ty)$ on the ambient tangent space. This gives the
claimed eigenvalue equation after applying $\operatorname{Ad}(t^{-1})$.
The linear form defining positivity is the same at every $ty$.

An element normalizing the torus and commuting with $t$ acts on the labels
through its action on $a$, preserving $\lambda$, by conjugation of common
vectors. Use the positive representative of each pair
$(a,\lambda),(-a,\lambda^{-1})$ for which both labels occur. The induced
permutation of these representatives preserves products by `permute`.
`parity` multiplies the characters $a$ over those pairs.
