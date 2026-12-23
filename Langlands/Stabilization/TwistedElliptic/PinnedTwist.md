# A pinned representative and its descent

In the proof of Lemma III.2.1 of J.-P. Labesse, *Stable twisted trace
formula, elliptic terms* (2004), p. 499, one chooses an automorphism
preserving an \(F\)-splitting in a prescribed inner class and uses its
rationality. This module supplies the factorization and descent arguments
for that step of `TwistedInnerFormStatement`. The lemmas are internal
consequences of the theory of pinned automorphisms and Galois descent.

## Factorization and rigidity

Let \(p\) be a split pinning of \(H\). Over an algebraically closed field
\(K\), `PinnedTwist.exists_pinned` writes an automorphism as
\(\operatorname{Int}(r)\circ f\), where \(f\) is the group automorphism
of a self-isomorphism of \(p\) and \(r\in H(K)\). After forming the
adjoint quotient, the proof uses
`PinnedAutomorphismGroup.exists_eq_innerHom_mul_lift` to factor the
automorphism using a point of that quotient and a based root datum
automorphism. Surjectivity and local finite presentation give a lift of
the quotient point by `exists_rationalPointLift`.

`PinnedTwist.inner_trivial` considers an inner automorphism normalizing
the pinned torus and sending each pinned simple root vector to a pinned
simple root vector. Its action on the character lattice comes from a Weyl
element. Transport of weight spaces and disjointness for distinct weights
identify the image root of each nonzero simple root vector. The Weyl
element thus maps the simple roots into themselves, hence onto themselves
by finiteness. It is the identity since it preserves the base. Characters
then show that the torus automorphism is trivial. The rigidity theorem
`hom_eq_of_torus_of_rootVector` compares the inner automorphism with the
identity on the torus and the pinned vectors.

## Descent

Suppose the pinning over \(K\) comes with `GaloisCompatiblePinningData`
over \(k\). For a pinned automorphism \(f\), suppose its conjugate under
\(\sigma\in\operatorname{Aut}_k(K)\) is \(\operatorname{Int}(n)\circ f\).
The torus inclusion descends up to its specified identification, so
`PinnedTwist.conjugate_normalizes` transports the square for \(f\) to
one for the conjugate. Comparing the squares shows that \(n\) normalizes
the torus. On the Lie algebra, the semilinear Galois action carries the
chosen simple root vectors to one another, as does the differential of
\(f\). Applying the differential formula for the conjugate and using
surjectivity of these permutations gives the vector condition for
\(\operatorname{Int}(n)\). Thus `PinnedTwist.fixed_of_inner` deduces
\({}^{\sigma}f=f\) by `inner_trivial`.

For a Galois extension, `PinnedTwist.descends` applies this argument for
every \(\sigma\), translates the fixedness equations into compatibility
with the descent isomorphisms, and uses `Descent.GaloisHom.iso` to obtain
an automorphism over \(k\) whose base change is \(f\).
