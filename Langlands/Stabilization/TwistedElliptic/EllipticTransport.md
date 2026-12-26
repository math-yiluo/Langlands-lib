# Ellipticity is invariant under stable conjugacy

This module proves the first assertion of `EllipticClassesStatement`
(Labesse 2004, V.1.2 and V.2.1, pp. 523–525): if $p\theta$ is elliptic and
$q\theta$ is stably conjugate to it, then $q\theta$ is elliptic. The main
result is `EllipticTransport.isElliptic`. Throughout, $x\in G(\bar F)$ is a
stable transporter from $p$ to $q$: `endpoint θ p x = geometricPoint q`, that
is $x^{-1}p\,\theta(x)=q$, and `IsStableTransporter hG θ p x`, that is
$x\,\sigma(x)^{-1}\in I_p(\bar F)$ for every $\sigma$. Here $\bar F$ is
`AlgebraicClosure F`, $I_p$ is the stable centralizer `stable hG θ p` and
$\iota_p$ is `stableι hG θ p`.

For the transport argument we work over a field $F$ of characteristic
zero, as is automatic for the number fields in `EllipticClassesStatement`.
The lemmas `hom_ext_geom`, `isCentral_of_geom`, `exists_conj_descent` and
`EllipticTransport.isElliptic` assume `[CharZero F]`. The compatibility
lemma `conjHom_compat` works in any characteristic because its smooth
source allows us to check equality of morphisms on geometric points.

`IsElliptic hG θ p` has two parts: $p\theta$ is quasi-semisimple, and some
split component $a\colon A\to I_p$ of $I_p$ is also the split component of
the twisted centre $Z(G)\cap G^\theta$ (`IsTwistedSplitComponent`). Each
part is transported on its own.

## Quasi-semisimplicity

`adjoint_points` computes the twisted adjoint action $\mathrm{Ad}(q)\circ\theta$
on geometric points. `adjoint_baseChange` uses the relation
$q=x^{-1}p\,\theta(x)$ to show that, over $\bar F$,
$$
\mathrm{Ad}(q)\circ\theta=\mathrm{Int}(x)^{-1}\circ\mathrm{Ad}(p)\circ\theta\circ\mathrm{Int}(x),
$$
with $\mathrm{Int}(x)$ written via `innerIso`. Both sides are homomorphisms
of the base change of $G$, so they are compared on $\bar F$-points with
`baseChange_hom_ext_of_basePoints`. In `quasiSemisimple`, a Borel pair
$(B,T)$ of $G_{\bar F}$ that is stable under $\mathrm{Ad}(p)\circ\theta$ is
carried by $\mathrm{Int}(x)^{-1}$ to a Borel pair stable under
$\mathrm{Ad}(q)\circ\theta$.

## Galois descent of a conjugated homomorphism

Let $j\colon B\to G$ be a homomorphism from a smooth affine group, and suppose
that conjugation by $x$ and conjugation by each $\sigma(x)$ agree on the
geometric points of $j$. Then `exists_conj_descent` produces a homomorphism
$\psi\colon B\to G$ over $F$ whose geometric points are
$x\,j(t)\,x^{-1}$. Over $\bar F$, the candidate is `conjHom j x`, which is
$j$ followed by `innerIso`. `conjHom_compat` checks Galois compatibility.
By `descent_conjugate_inclusion` and `descentBaseChangeIso_naturality`, the
Galois twist of `conjHom j x` is conjugation by $\sigma(x)$ (computed with
`basePoints_descentBasePoint`). `Descent.GaloisHom.exists_hom` then descends
the homomorphism to $F$.

## The split component

`splitComponent` does the main work. Let $a\colon A\to I_p$ be a split
component of $I_p$ such that $a$ followed by $\iota_p$ is a twisted split
component.

1. The image of $\iota_p\circ a$ lies in the twisted centre. The twisted
   centre lies in $I_q$ (third clause of `StableCentralizerStatement`, from
   `stableCentralizer`), and $\iota_q$ is a closed immersion. So
   `IsSplitSubtorus.factorInClosedSubgroup` gives a split subtorus
   $a'\colon A\to I_q$ with $\iota_q\circ a'=\iota_p\circ a$. The second
   condition of ellipticity then holds for $a'$ without change, because
   `IsTwistedSplitComponent` depends only on the composite into $G$.
2. $\iota_p\circ a$ is central in $G$, since the twisted centre lies in the
   centre (`isCentral_iff_range_le_center`). Hence $a'$ is central in $I_q$
   (`IsCentral.of_comp`, $\iota_q$ being a monomorphism).
3. Maximality. Let $i'\colon A'\to I_q$ be a central split torus and
   $f\colon A\to A'$ with $i'\circ f=a'$. Write $j=\iota_q\circ i'$ and
   $b=x\,\sigma(x)^{-1}\in I_p(\bar F)$. Conjugation by $x$ carries $I_q$
   onto $I_p$ (`conj_mem`, from the transport clause of
   `StableConjugacyStatement`), so $x^{-1}bx\in I_q(\bar F)$. Since $i'$ is
   central in $I_q$, $x^{-1}bx$ commutes with $j(t)$. From
   $\sigma(x)=b^{-1}x$ we get
   $\sigma(x)\,j(t)\,\sigma(x)^{-1}=x\,j(t)\,x^{-1}$, so
   `exists_conj_descent` gives $\psi_0\colon A'\to G$ over $F$ with
   geometric points $x\,j(t)\,x^{-1}$. These lie in $I_p(\bar F)$. By
   `range_le_of_algebraicClosurePoints` (with `exists_pt` and `exists_pt'`
   translating between the two descriptions of $\bar F$-points) and
   `SubgroupFunctor.IsRepresentedBy.factorHom`, $\psi_0$ factors as
   $\iota_p\circ\psi$ with $\psi\colon A'\to I_p$. The same commutation
   shows that the geometric points of $\psi$ are central in $I_p(\bar F)$.
   So $\psi$ is central by `isCentral_of_geom`. Because $a$ is a split
   component, `IsSplitComponent.exists_factor` gives $g'\colon A'\to A$ with
   $a\circ g'=\psi$.

   Then $g'$ is inverse to $f$. Both identities are checked on geometric
   points after composing with the closed immersions $a,\iota_p$ and
   $i',\iota_q$ (`cancel_closed`, `hom_ext_geom`). For $s\in A(\bar F)$, the
   point $\iota_p a(g'f(s))$ equals $x\,\iota_p a(s)\,x^{-1}$, which is
   $\iota_p a(s)$ because $\iota_p a(s)$ is central in $G(\bar F)$. For
   $t\in A'(\bar F)$, $\psi_0(t)=\iota_p a(g'(t))$ is central, so
   $j(t)=x^{-1}\psi_0(t)\,x=\psi_0(t)$, which is the point
   $\iota_q i'(f g'(t))$. Hence $f$ is an isomorphism and $a'$ is a split
   component of $I_q$.

`isElliptic` combines `quasiSemisimple` and `splitComponent`.

## Auxiliary facts

- `central_commute`: the geometric points of a central homomorphism are
  central in $G(\bar F)$.
- `hom_ext_geom`: over a field of characteristic zero, homomorphisms out of
  an affine group of finite type are equal when they agree on $\bar F$-points
  (`hom_ext_of_affinePoints`). Characteristic zero is needed: in
  characteristic $p$ the identity and the trivial endomorphism of $\mu_p$
  agree on all geometric points.
- `isCentral_of_geom`: over a field of characteristic zero, for affine groups
  of finite type, a homomorphism
  $c\colon H\to G$ whose geometric points are central in $G(\bar F)$ is
  central. The two maps $H\times G\to G$, $(h,y)\mapsto c(h)y$ and
  $(h,y)\mapsto y\,c(h)$, agree on $\bar F$-points of the product group, so
  they are equal by `hom_ext_of_affinePoints`.
- `closed_inj`, `cancel_closed`: closed subgroups are injective on points
  and cancel on the right.
