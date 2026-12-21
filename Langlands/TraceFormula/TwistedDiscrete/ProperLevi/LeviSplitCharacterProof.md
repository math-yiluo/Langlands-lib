# Ambient characters on a Levi split component

`leviSplitCharacter` proves `LeviSplitCharacterStatement`. Let $G$ be connected
reductive over a number field $F$, and let $P=MU$ have the given rational root
presentation. Suppose two homomorphisms $\chi,\psi$ from $G(\mathbb A_F)$ to
the circle agree on the canonical positive split centre $A_G$. Then they
agree on the image of $A_M$ in $G(\mathbb A_F)$.

## The norm on the maximal split torus

Write $i:T\to G$ for the maximal split torus in the presentation and $T^+$
for its intrinsic positive subgroup. Let $W$ be the finite relative Weyl group
of $i$, with $n=|W|$. We prove agreement on all of $i(T^+)$. The argument
uses the integral norm of `Langlands.GroupScheme.Rational.WeylTorusNorm`.
The sum of the torus automorphisms acts on points by
\[
  N(y)=\prod_{w\in W}w(y)
\]
by `comp_groupHom_sum`.

For $y\in T(\mathbb A_F)$ each $w$ has a representative in the rational
normalizer. By `comp_normalizingAut_hom`, $i(w(y))$ is conjugate to $i(y)$
by that representative viewed as an adelic point. Thus any ambient
circle-valued homomorphism $\eta$ satisfies
\[
  \eta(i(N(y)))=\prod_{w\in W}\eta(i(w(y)))=\eta(i(y))^n.
\]
In `character_norm` we take the product under the homomorphism $\eta\circ i$
on the commutative torus. Conjugation invariance uses the extension of this
homomorphism to the ambient group.

For $y\in T^+$ the point $i(N(y))$ belongs to $A_G$ (`norm_mem_canonical`).
Indeed, `relativeRootSystem` and `HasRelativeRootSystem.exists_isRelativeReflection`
provide reflections for all relative roots. Hence `relativeWeylTorusNorm_isCentral`
gives centrality of $i\circ N$. By `IsSplitComponent.exists_factor` this map
from a split torus factors through the chosen split component of $G$. The
factor carries $y$ to a positive point by `map_intrinsicSubgroup_le`, and
`canonicalSubgroup_eq_imageSubgroup` identifies the resulting image in $G$.

## Divisibility and restriction to the Levi

Given $x\in T^+$, take $y\in T^+$ with $y^n=x$. In `exists_positive_root`
we choose a splitting of $T$, use `positiveLogEquiv` to identify $T^+$
with the additive real character dual, and divide the logarithm of $x$ by
$n$. This is possible because $W$ contains the identity. Applying the two
norm calculations to $y$ yields
\[
  \chi(i(x))=\chi(i(N(y)))=\psi(i(N(y)))=\psi(i(x)).
\]
Taking the root in $T^+$ avoids cancelling an $n$th power in the circle,
which can have nontrivial $n$-torsion. This proves `agree_on_torus` without
continuity or triviality on rational points.

Finally let $a:A\to M$ be the split component of the presentation. By
`imageSubgroup_eq_canonicalSubgroup`, each $b\in A_M$ has the form $a(u)$
for $u\in A^+$. The presentation gives $f:A\to T$ with
$i\circ f=p\circ l\circ a$ (`r.isCompatible.factor_comp`). Again
`map_intrinsicSubgroup_le` gives $f(u)\in T^+$. Agreement at $i(f(u))$ is
therefore the desired equality at the image of $b$.
