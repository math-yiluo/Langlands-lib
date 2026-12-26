# Rational classes inside a stable elliptic class

The theorem `ellipticClasses` proves `EllipticClassesStatement`, the
regrouping of rational elliptic classes into stable classes in Labesse (2004),
V.1.2 and V.2.1, pp. 523–525, following the cohomological description of
stable conjugacy in III.1, pp. 497–498. Throughout, $G$ is a connected
reductive group over a number field $F$ (`IsConnectedReductive G`, with
`[Field F] [NumberField F]`) and $\theta$ is an $F$-automorphism of $G$
(`θ : G ≅ G`). The statement has four parts. The proof takes them in turn.

1. Stability of ellipticity under stable conjugacy is
   `EllipticTransport.isElliptic`, proved in the module
   `Langlands.Stabilization.TwistedElliptic.EllipticTransport`.
2. A set of rational representatives exists. `exists_representatives` picks
   the chosen representatives `Quotient.out` of any equivalence relation, and
   rational twisted conjugacy is an equivalence relation by
   `conj_equivalence`.
3. A set of stable representatives exists by the same argument. Stable
   conjugacy is an equivalence relation by the first clause of
   `StableConjugacyStatement` (`stableConjugacy`).
4. The class map and its fibres are given by `counting`. This theorem takes
   part 1 as a hypothesis.

Notation: $\bar F$ is `AlgebraicClosure F`, $I_p$ is the stable centralizer
with inclusion $\iota_p$, and $G_p$ is the full twisted centralizer
(`full hG θ p`).

## The transporter invariant

Let $x\in G(\bar F)$ be a stable transporter at $p$, so
$x\,\sigma(x)^{-1}\in I_p(\bar F)$ for all $\sigma$. The predicate
`Inv hG θ p x c` says that the class $c\in H^1(F,I_p)$ contains a cocycle
whose image under $\iota_p$ is $\sigma\mapsto x\,\sigma(x)^{-1}$. This is
the condition `HasInvariant` of the statement. Its properties:

- `exists_inv`: such a class exists. The boundary lifts pointwise to
  $I_p(\bar F)$. Since $\iota_p$ is injective on points (`closed_inj`), the
  lift satisfies the cocycle identity, and it is locally constant in
  $\sigma$ because $\sigma\mapsto\sigma(x)$ is.
- `Inv.unique`: the class is unique (`class_eq_iff`).
- `Inv.left`, `Inv.right`: the class does not change under left
  multiplication of $x$ by $I_p(\bar F)$ or right multiplication by $G(F)$.
- `Inv.factor`: if $x$ and $y$ have the same class, then
  $x^{-1}a\,y$ is a rational point $g\in G(F)$ for some
  $a\in I_p(\bar F)$. Equality of classes (`class_eq_iff`) supplies $a$,
  and then $x^{-1}a\,y$ is Galois-fixed, hence rational (`descend`).
- `Inv.kernel`, `exists_kernel`: the class lies in
  $D(I_p,G;F)=\ker[H^1(F,I_p)\to H^1(F,G)]$, because its image is the
  coboundary of $x$.
- `Inv.indexKernel`, `exists_full`: when $x\in G_p(\bar F)$, the class lies
  in $\ker[H^1(F,I_p)\to H^1(F,G_p)]$ (`IndexKernel`). Conversely, a cocycle
  of an element of that kernel is a coboundary $t\,\sigma(t)^{-1}$ in $G_p$,
  and the image $u$ of $t$ in $G(\bar F)$ has that element as its invariant.

Composition of transporters is handled by `transporter_mul` and
`transporter_inv_mul`. `conj_mem` (from `EllipticTransport`) states that
conjugation by a stable transporter from $p$ to $q$ carries $I_q(\bar F)$
onto $I_p(\bar F)$. `mem_full_iff` characterises $G_p(\bar F)$ as the
transporters from $p$ to itself.

## The class map

Let $p$ be a stable representative and $k\in D(I_p,G;F)$.

- `exists_represents`: some element of the rational representatives
  represents $k$. A cocycle in $k$ becomes a coboundary
  $\sigma\mapsto t\,\sigma(t)^{-1}$ in $G$, so $t$ is a stable transporter
  with invariant $k$. The fixed-coset map of `StableConjugacyStatement` gives
  a rational point at the endpoint of $t$. That point is elliptic by part 1,
  so it is rationally conjugate, by some $g$, to a chosen representative
  $q$. Then $t\,g$ is a transporter from $p$ to $q$ with the same invariant
  (`Inv.right`, `endpoint_mul`, `geo_conj`).
- `represents_unique`: two representatives $q_1,q_2$ of $k$ coincide. By
  `Inv.factor` their transporters differ by
  $a\in I_p(\bar F)\subseteq G_p(\bar F)$ on the left and $g\in G(F)$ on
  the right, so $q_2$ is the rational conjugate of $q_1$ by $g$ (checked on
  geometric points with `geo_injective`). Uniqueness of the representative
  of a rational class then gives $q_1=q_2$.

So `Represents` is the graph of a function $r$, and `IsClassMap` holds.

## The fibres

Let $q$ be a rational representative. Let $p_0$ be its stable representative
and $y$ a stable transporter from $p_0$ to $q$. For each
$j\in\ker[H^1(F,I_q)\to H^1(F,G_q)]$ choose $u_j\in G_q(\bar F)$ with
invariant $j$ (`exists_full`). The map $j\mapsto(p_0,k_j)$, where $k_j$ is
the invariant of $y\,u_j$ (`exists_kernel`), lands in the fibre over $q$.
It is a bijection.

- Injective: if $k_j=k_{j'}$, then `Inv.factor` gives
  $(y\,u_j)^{-1}a\,(y\,u_{j'})=g$ with $a\in I_{p_0}(\bar F)$ and
  $g\in G(F)$. Conjugating $a$ back to $I_q$ by $y$
  (`conj_mem`) shows that $u_{j'}$ and $u_j$ define the same class at $q$
  (`Inv.left`, `Inv.right`, `Inv.unique`).
- Surjective: an element $(p,k')$ of the fibre has a transporter $x$ from
  $p$ to $q$ with invariant $k'$. So $p$ is stably conjugate to $q$, and
  uniqueness of stable representatives gives $p=p_0$. Then
  $y^{-1}x\in G_q(\bar F)$ (`mem_full_iff`, `endpoint_mul`) defines a class
  $j$ in the kernel at $q$ (`transporter_inv_mul`, `exists_inv`,
  `Inv.indexKernel`), and the same factorisation argument identifies $k'$
  with $k_j$.

The inverse of this bijection is the equivalence required in the fourth part
of the statement.
