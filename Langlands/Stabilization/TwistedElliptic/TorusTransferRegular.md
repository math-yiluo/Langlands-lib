# Regular powers and rational conjugacy on the simply connected cover

`TorusTransferRegular` supplies the point calculations used by
`QuasiSplitTorusTransferProof`. The reduction follows the regular-element
argument of Kottwitz, *Rational conjugacy classes in reductive groups*
(1982), Lemma 2.1 and Corollary 2.2. It adapts the proofs in
`Stabilization.Elliptic.TwistedTorusRegularPoint`, `TwistedTorusDerived`
and `SimplyConnectedClassRationalProof` to fields in any universe.
`pts` denotes a homomorphism on geometric points and `pts_smul` expresses
its Galois equivariance.

## Choosing a power before choosing the point

Let $D$ be the derived subgroup of a connected reductive group $H$, with
inclusion $d$, and let $\pi:C\to D$ be its simply connected cover.
`exists_centralTorus_decomposition` uses the central isogeny
$Z\times D\to H$ for a maximal central torus $z:Z\to H$. Over an
algebraically closed extension every point is $z(a)d(e)$. Take $m$ to be
the order of the group of geometric points of the kernel. If $z(a)=d(e)$,
then $(a,e^{-1})$ lies in the kernel, so $a^m=1$.

Suppose the geometric conjugacy class of $w=z(a)d(e)$ is Galois-stable.
For each automorphism $\sigma$ write the conjugator as a central element
times $d(v)$. Then
$$
z(\sigma a)d(\sigma e)=z(a)d(vev^{-1}).
$$
The ratio $z(\sigma a)z(a)^{-1}$ lies in $d(D)$, so $\sigma(a^m)=a^m$.
Raising the equality to the $m$-th power and cancelling gives
$\sigma(e^m)=ve^mv^{-1}$. This is the calculation of
`Elliptic.TwistedTorusAlgebra.stable_pow`.

`lift_power` handles the second finite kernel. Let $n$ be the order of
$\ker(\pi)(\bar F)$. Two lifts through $\pi$ differ by a central point
killed by $n$ and hence have the same $n$-th power. Lift $e^m$ to $y_0$
and the conjugator $v$ to $v_0$. The points $\sigma y_0$ and
$v_0 y_0 v_0^{-1}$ have the same image. Thus $y=y_0^n$ has Galois-stable
conjugacy class. In `stable_decomposition` we obtain
$$
  w^{mn}=z(a^{mn})d(\pi(y)),\qquad \sigma(a^{mn})=a^{mn}.
$$
Both kernel orders depend only on the chosen groups and maps.

## Finding a point with strongly regular power

Over a characteristic-zero field, `exists_rationalPoint_pow_stronglyRegular`
starts with an isomorphism over the algebraic closure from a torus to a
maximal torus. The latter contains a nonempty open set on which every
point has its full scheme-theoretic centralizer contained in the torus.
Pull back this open set along the isomorphism and the positive power map.
The power map on the split torus is surjective, as seen by factoring it
into two isogenies using the cocharacter lattice. Density of rational
points in the torus now gives the required rational point. The statement
of the centralizer containment tests points on arbitrary schemes over
the algebraic closure.

## Rationality for the cover

`isQuasiSplit_derived` intersects a rational geometric Borel of $H$ with
its smooth connected normal subgroup $D$. For the simply connected
quasi-split group, `fixed_conjugate` uses `quasiSplitSteinbergQuotient`,
the class quotient form of Steinberg rationality. A Galois-stable class
maps to a fixed point of the quotient. In `exists_rationalPoint_of_fixed`
we take an affine neighbourhood of its image and descend the coordinate
values by the fixed-field theorem. The quotient's rational lifting property
gives a rational representative in that fibre. Its conjugacy to the
original point over some extension follows from the fibre property using
the centralizer bound in a **geometric** torus. The transporter is now
nonempty and of finite type over the algebraic closure. Taking a closed
point gives a conjugator over the algebraic closure itself. Inverting it
puts the original point in the Galois-fixed subgroup.
