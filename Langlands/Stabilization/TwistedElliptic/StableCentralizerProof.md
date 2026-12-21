# Proof of the stable centralizer statement

`Langlands.Stabilization.TwistedElliptic.stableCentralizer` proves
[`StableCentralizerStatement`](StableCentralizer.md) at an arbitrary universe
`u`. The source, notation and scope are those of the statement's page: $G$ is
a connected reductive group over a field $F$ of characteristic zero, $\theta$
an automorphism of $G$, $p\in G(F)$, $C$ the closed fixed group of
$\operatorname{Int}(p)\circ\theta$ (`Centralizer.full`), $D=C^\circ$,
$Z_L=Z(G)^\theta$ (`twistedCenter θ`), and $I$ the schematic image of the
multiplication map
$$
m:(C\cap Z(G))\times C^\circ\to C
$$
(`Centralizer.multiplication`), included in $G$ by `stableι`. Write
$q:(C\cap Z(G))\times C^\circ\to I$ for `AffineHomImage.projection m` and
$j:I\to C$ for `AffineHomImage.inclusion m`, so that $q\circ j=m$. The proof
uses only this construction, for every $p$; it does not use the
quasi-semisimplicity of $p\theta$.

## Two facts about central points

* `centralPart_mem_center`: the image in $G$ of a point of $C\cap Z(G)$ is
  central on every test. This is the pullback square of the intersection
  followed by the representation of the scheme centre by
  `Centralizer.ambientCenter`.
* `mem_fixed_iff_of_mem_center`: a central point $x$ of $G$ over a test $U$
  is fixed by $\theta$ exactly when it is fixed by
  $\operatorname{Int}(p)\circ\theta$. By `comp_innerIso_hom` the second
  condition reads $p\,\theta(x)\,p^{-1}=x$, where $p$ also denotes the
  constant point over $U$. Since $x$ commutes with $p$, this is equivalent
  to $\theta(x)=x$ by cancelling $p$.

`comp_multiplication` evaluates $m$ on a point $w$ of the product as the
product of the images of its two components, and `comp_projection_stableι`
gives the same formula for $w\circ q\circ j$ in $G$.

## The inclusions of subgroup functors

* Closedness. The underlying morphism of `stableι` is the composite of the
  closed immersion $j$ with the closed immersion of $C$ into $G$
  (`Centralizer.full`'s field `closed`), hence is a closed immersion.
* `range_multiplication_le`: if $x=y\circ m$ in $C$, then $y\circ q$ is a
  point of $I$ with the same image in $G$. So the image of $m$, composed into
  $G$, lies in $I$.
* `neutral_le_stable`: a point $d$ of $C^\circ$ is the image of $(1,d)$.
* `twistedCenter_le_stable`: a point $z$ of $Z_L$ is central and fixed by
  $\theta$, hence fixed by $\operatorname{Int}(p)\circ\theta$. So $z$ comes
  from $C$, and as a central point from the representative of $Z(G)$. The
  pullback property of the intersection gives a point $v$ of $C\cap Z(G)$
  over $z$, and $z$ is the image of $(v,1)$.
* `stable_le_full`: a point of $I$ maps into $C$ through $j$, and $C$
  represents the fixed subgroup functor.

## Geometric points

The projection $q$ is flat and surjective on underlying schemes by
`AffineHomImageHopfAdapter.flat_and_surjective`. Its input, faithful flatness
of finite-type Hopf algebras over Hopf subalgebras, is
`HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem`;
the source is affine and of finite type by the instances `productAffine` and
`productFiniteType`. `projection_surjective` records the surjectivity.
`projection_locallyOfFiniteType` shows that $q$ is locally of finite type,
since its composite with the structure morphism of $I$ is that of the
source.

`exists_lift_of_surjective` is a general lifting lemma: if $f:X\to Y$ is
surjective and locally of finite type and $K$ is algebraically closed, every
$y:\operatorname{Spec}K\to Y$ lifts through $f$. The base change
$\operatorname{Spec}K\times_Y X\to\operatorname{Spec}K$ is surjective and
locally of finite type, so its source is a nonempty Jacobson space with a
closed point. Mathlib's `pointOfClosedPoint` turns this closed point into a
section over $\operatorname{Spec}K$, and its second projection is the lift.
`exists_projection_lift` applies this to $q$ and to the test
$U=\operatorname{Spec}K$ over $\operatorname{Spec}F$, for an algebraically
closed extension $K/F$; the scheme morphism over $F$ is recovered with
`Over.homMk`.

For the product description, let $x\in I(U)$. Lift it to a point $w=(v,d)$
of the product. By `comp_projection_stableι`, $x=z\cdot d'$ with $z$ the image
of $v$ and $d'$ the image of $d$ in $G$. Here $z$ is central by
`centralPart_mem_center` and fixed by $\operatorname{Int}(p)\circ\theta$,
since it comes from $C$; by `mem_fixed_iff_of_mem_center` it is fixed by
$\theta$, so $z\in Z_L(U)$. Also $d'\in D(U)$. Conversely
$Z_L(U)\,D(U)\subseteq I(U)$ by the two inclusions above, since $I(U)$ is a
subgroup.

## Rational points and the index

`schemeCentralizer`, applied to the representative $C\to G$ with its smooth
affine structure (`fullSmooth`, `fullAffine`), gives three facts: $C(F)$ maps
onto `(rationalTwist θ).centralizer p`; the image $H$ of $C^\circ(F)$, which
is `neutralPoints C.hom`, lies in it; and the left cosets of $H$ in that
centralizer are in bijection with
`IdentityComponent.RationalComponentQuotient C.group`. This quotient is
finite by `IdentityComponent.finite_rationalComponentQuotient`.

* $H\le I(F)$ is `neutral_le_stable` on the test $\operatorname{Spec}F$.
* $I(F)\le C(F)$: a rational point $y$ of $I$ has image that of $y\circ j$.
* Since $H\le I(F)$, the identity induces a surjection from the left cosets
  of $H$ onto those of $I(F)$, both taken inside the rational centralizer.
  Hence the coset set counted by `iota` is finite. It is nonempty, so its
  `Nat.card` is positive.

The finiteness argument and the geometric description use only the image
construction. No comparison with Labesse's definition through the simply
connected cover is made, and the rational points of $I$ are not claimed to
be products of rational points.
