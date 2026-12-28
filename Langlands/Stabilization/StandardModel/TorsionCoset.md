# A dense family from a torsion translate

Let $G$ be connected and algebraic, $s\in G$ with $s^k=1$ for some
$k>0$, and $T$ a torus of $C=C_G(s)^\circ$ with $C_C(T)^\circ\le T$.
The lemma `dense` proves that the conjugates of $sT$ test polynomial
identities on $G$. More generally `dense_translate` treats a finite-order
normalizer $s$ of $G$ and tests polynomial identities on $sG$. In that case
the proof applies the differential criterion after translating back by $s^{-1}$.

For a torsion point $t\in T$ assume that $t^k$ has centralizer equal
to the centralizer of $T$. Then $(st)^k=t^k$, so every element of
$G$ centralizing $st$ centralizes $T$, and hence centralizes $s$ as
well. Taking identity components twice shows $C_G(st)^\circ\le T$.
Thus $st$ has finite order and its translate of its connected
centralizer lies in $sT$. The derivative argument of
`ConjugateDensity.finite_order` applies.

For a fixed conjugator the derivative is Laurent in the parameters of
$T$. To test it on these torsion points, multiply the finite weight
set by $k$ in the character lattice and use `RegularTorsion.avoiding`.
Since multiplication by $k$ is injective, this gives precisely the
separations needed at $t^k$. The vanishing ideal of the union of
conjugates is therefore stable under every tangent derivative.

The union contains $s$. The lemma `shifted` translates a set containing
$s$ by $s^{-1}$ and checks stability by differentiating the translated
polynomial. `GenericExponential.polynomial` then applies at the identity.
