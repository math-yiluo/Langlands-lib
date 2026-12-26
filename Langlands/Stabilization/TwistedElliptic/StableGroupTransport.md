# Transport of the stable centralizer in an endoscopic group

The module proves the transport rules for `EllipticEndoscopy.stableGroup`
used in [`EndoscopicAutomorphismGeometryStatement`](EndoscopicAutomorphismGeometry.md).
It also proves the first clause, that stable conjugacy is an equivalence relation.
For a geometric point $p$ of the endoscopic group $H$ (a point over the
algebraic closure $\bar F$), `A.stableGroup p` is the image, under the
identification `geomEquiv` of geometric points with rational points of the base
change $H_{\bar F}$, of the $\bar F$-points of the stable centralizer $I_p$ of
[`StableCentralizerStatement`](StableCentralizer.md) for the identity twist.
The input on $I_p$ is the product description proved by
`stableCentralizer`. Over the algebraic closure of a number field,
$$
I_p(\bar F)=\bigl(Z(H)\cap C(p)\bigr)(\bar F)\cdot C(p)^\circ(\bar F),
$$
where $C(p)$ is the fixed group of $\operatorname{Int}(p)$ (`Centralizer.full`).

## The product description

The namespace `StableGroupTransport` uses a morphism $c:C\to G$ of group
schemes over a field $k$.

* `ProductMem A B x` says that $x=z\,d$ with $z\in A$ and $d\in B$, for two
  subgroups $A,B$ of a group.
* `central c` is the subgroup functor $Z(G)\cap\operatorname{range}(c)$, and
  `neutral c` is the range of $C^\circ\to C\to G$, for smooth affine $C$.
* `stable_points_product` assumes $G$ connected reductive and $k$ algebraically
  closed of characteristic zero. A rational point lies in `stablePoints hG θ p` exactly
  when it is a product of a rational point of `central` and one of `neutral`,
  both for the representative $c$ of the fixed group of
  $\operatorname{Int}(p)\circ\theta$. The proof evaluates the product clause of
  `stableCentralizer` on the test $\operatorname{Spec}k$. There `twistedCenter θ`
  equals `central c` by `mem_fixed_iff_of_mem_center`.

The private lemma `product_iso` shows that an isomorphism $e:G\cong H$ with
$e\circ f=g\circ e$ carries the product set for the fixed subgroup of $f$ onto
that for $g$. The fixed subgroup functor of $g$ is the pullback of that of $f$
along $e^{-1}$. The identity components of two smooth affine representatives of
one subgroup functor have the same range (`IsRepresentedBy.identityComponentIso_hom_comp`).
The centre is preserved by `mem_center_comp_iso_iff`. Combining this with
`stable_points_product` proves `stable_iso`. An isomorphism intertwining the
two adjoint twists $\operatorname{Int}(p)\circ\theta$ and
$\operatorname{Int}(q)\circ\theta_2$ carries `stablePoints` at $p$ onto
`stablePoints` at $q$.

## Transport rules for `stableGroup`

These transport rules apply to an elliptic pair `A` over a number field $F$.

* `geomReductive` proves $H_{\bar F}$ is connected reductive by
  `connectedReductiveFieldExtensionStatement`.
* `mem_stableGroup_iff` expresses membership in `A.stableGroup p` on rational
  points of $H_{\bar F}$.
* `geomEquiv_symm_onPoints` gives compatibility of `geomEquiv` with a morphism of
  group schemes and its base change (`baseChangeCoeffEquiv_map`).
* By `mem_stableGroup_conj`, $z\in I_{y^{-1}py}$ if and only if
  $yzy^{-1}\in I_p$. Apply `stable_iso` to $\operatorname{Int}(y)$, which
  intertwines $\operatorname{Int}(y^{-1}py)$ and $\operatorname{Int}(p)$.
* For an isomorphism $e$ of endoscopic groups over $F$, `mem_stableGroup_iso`
  gives $z\in I_p$ if and only if $e(z)\in I_{e(p)}$. Apply `stable_iso` to
  the base change of $e$, which intertwines $\operatorname{Int}(p)$ and
  $\operatorname{Int}(e(p))$ (`innerIso_hom_comp`).
* `stableGroup_central_mul` gives $I_{cp}=I_p$ for a central geometric point $c$.
  The point $c$ stays central after base change (`center_baseChange`,
  `HomScheme.mem_baseChange_basePoints_iff`). So
  $\operatorname{Int}(c)$ is the identity, and `stable_iso` applies to the
  identity isomorphism.

## Stable conjugacy is an equivalence

`stable_equivalence` proves that `A.Stable` is an equivalence relation on
geometric points. Recall that `A.Stable p q` means $q=x^{-1}px$ with
$x\,\sigma(x)^{-1}\in I_p$ for every $\sigma\in\operatorname{Gal}(\bar F/F)$.

* For reflexivity take $x=1$.
* For symmetry, if $q=x^{-1}px$, take $x^{-1}$. The conjugate of
  $x^{-1}\sigma(x)$ by $x$ is $\sigma(x)x^{-1}=\bigl(x\,\sigma(x)^{-1}\bigr)^{-1}\in I_p$,
  so $x^{-1}\sigma(x)\in I_q$ by `mem_stableGroup_conj`.
* For transitivity, if $q=x^{-1}px$ and $r=y^{-1}qy$, take $xy$. Then
  $$
  xy\,\sigma(xy)^{-1}=x\bigl(y\,\sigma(y)^{-1}\bigr)x^{-1}\cdot x\,\sigma(x)^{-1},
  $$
  and the first factor lies in $I_p$ by `mem_stableGroup_conj`.

`stable_equivalence_points` restricts the relation to the rational points
`A.M.FPoints D`. This is the first clause of the statement.
