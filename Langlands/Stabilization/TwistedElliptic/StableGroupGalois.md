# Galois conjugation of the stable centralizer at a geometric point

The module proves `EllipticEndoscopy.smul_mem_stableGroup`. For an elliptic pair
`A` over a number field $F$, geometric points $p,z$ of the endoscopic group $H$
and $\sigma\in\operatorname{Gal}(\bar F/F)$,
$$
z\in I_p\implies\sigma(z)\in I_{\sigma(p)},
$$
where $I_p$ is `A.stableGroup p`, the stable centralizer of
[`StableCentralizerStatement`](StableCentralizer.md) for the identity twist.
It is used in the proof of [`EndoscopicAutomorphismGeometryStatement`](EndoscopicAutomorphismGeometry.md).
The namespace `StableGroupGalois` treats an extension $K/k$ and an automorphism
$\sigma$ of $K$ over $k$. The arguments about neutral components assume
$G_K$ connected reductive and $K$ of characteristic zero. The final product
argument also assumes $K$ algebraically closed. Rational points
of $G_K$ are moved by `rationalConjugate k K G σ`, and points over a test object
$T$ over $\operatorname{Spec}K$ are moved by `descentPoint` along the morphism
$\operatorname{Spec}\sigma$ (`galoisBaseMap`). The descended point lives over
$T$ regarded over $\operatorname{Spec}K$ through $\operatorname{Spec}\sigma$.

## Descent of points along `Spec σ`

* By `descentPoint_naturality`, descent commutes with precomposition by a
  morphism of test objects. Both sides are compared through
  `baseChangePointsEquiv`.
* `descentPoint_one` derives preservation of $1$ from `descentPoint_mul`.
* By `descentPoint_constantPoint`, the descent of the constant point at
  $\sigma(q)$ is the constant point at $q$. This follows from naturality and
  `descentPoint_rationalConjugate`.
* By `descentPoint_mem_fixed`, descent carries the centralizer of $\sigma(q)$ to
  the centralizer of $q$. A point $y$ lies in the centralizer of $\sigma(q)$ when
  $\sigma(q)\,y\,\sigma(q)^{-1}=y$, with $\sigma(q)$ read as a constant point.
  Descent is multiplicative and sends that constant point to $q$.
* By `descentPoint_mem_neutral`, descent carries the neutral part at $\sigma(q)$,
  the range of $C(\sigma(q))^\circ$ (`StableGroupTransport.neutral`), to the
  neutral part at $q$. By naturality it suffices to treat the universal point
  $y:C(\sigma(q))^\circ\to G_K$. Its descent lies in $C(q)$ by
  `descentPoint_mem_fixed`, and so comes from a morphism $g$ from
  $C(\sigma(q))^\circ$, regarded over $\operatorname{Spec}K$ through
  $\operatorname{Spec}\sigma$, to $C(q)$. The source is connected. Also $g$
  sends the twisted identity point to $1$, by `descentPoint_one` and the
  identification `galoisIdentityTestIso`. So $g$ factors through $C(q)^\circ$
  by `StableGroupTorus.neutral_lift`.

## Conjugation of rational points

* `rationalConjugate_mem_center` shows that $\sigma$ preserves central rational points.
  The Galois transport of the centre of $G_K$ is the centre, by
  `center_baseChange` and `SubgroupFunctor.descentTransport_baseChange`. Then
  `rationalConjugate_mem_galoisTransport_iff` applies.
* If $x$ lies in the neutral part at $p$, `rationalConjugate_mem_neutral`
  puts $\sigma(x)$ in the neutral part at $\sigma(p)$. Write
  $p=\sigma^{-1}(\sigma(p))$ and apply `descentPoint_mem_neutral` for
  $\sigma^{-1}$. By `SubgroupFunctor.mem_descentTransport_iff_descentPoint` this
  says that $x$ lies in the transport along $\sigma^{-1}$ of the neutral part at
  $\sigma(p)$. Since $x=\sigma^{-1}(\sigma(x))$,
  `rationalConjugate_mem_galoisTransport_iff` gives the claim.
* `rationalConjugate_mem_stablePoints` shows that $\sigma$ carries
  `stablePoints` at $p$ to `stablePoints`
  at $\sigma(p)$. By `StableGroupTransport.stable_points_product` a point of the
  stable centralizer is a product $c\,d$ with $c\in Z(G_K)(K)\cap C(p)(K)$ and $d$ in
  the neutral part. Then $\sigma(c)$ is central and so lies in
  $C(\sigma(p))$, and $\sigma(d)$ lies in the neutral part at $\sigma(p)$.

## Geometric points

`geomEquiv_symm_smul` identifies the Galois action on geometric points with
`rationalConjugate` on rational points of $G_{\bar F}$, by
`baseChangeCoeffEquiv_rationalConjugate`. With `mem_stableGroup_iff`, the
statement `smul_mem_stableGroup` becomes `rationalConjugate_mem_stablePoints`
for $K=\bar F$.
