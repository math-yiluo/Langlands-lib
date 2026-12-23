# Weighted restrictions of translated tests

For affine group schemes over a number field, `translatedRestriction` sends an adelic test $f$ on $G$, a morphism $j:M\to G$, a weight $w$ on $M(\mathbb A)$ and two families of points $a,b$ on $G(\mathbb A)$ to

$$q_z(m)=w(m) f\bigl(a(z)j(m)b(z)\bigr).$$

This construction isolates the Levi variable in a compact picture kernel. It also applies when the weight has noncompact support. Its regularity follows from the product decomposition of adelic points and the smooth slice criterion `HasSmoothTestSlices.family`.

## Uniform control

`exists_translatedRestriction_family` assumes a closed immersion, smoothness of both schemes with specified relative dimensions, local finite type of $M$, an adelically smooth $w$, and continuous $a,b$ on a compact parameter space. It realizes the displayed functions as adelic tests on $M$ forming an `IsEllipticTestFamily` for every finite list of tangent directions. The same tests work for all the lists.

* The set of $a(z)^{-1}g b(z)^{-1}$ with $g$ in the topological support of $f$ is compact. Its inverse image under the closed embedding on adelic points is compact and contains the topological support of every $q_z$.
* For a compact set of $g$, the conjugates $g^{-1}lg$ of sufficiently small finite points $l$ belong to any prescribed open finite level, uniformly in $g$. This follows from the tube lemma applied to conjugation using the finite projection of $g$. Take $g=b(z)$, pull back along the finite point map and intersect with the right level of $w$. This gives one level of right invariance for the whole family.
* `exists_common_left_level` applies the same conjugation argument to the common compact set in $M(\mathbb A)$. Right invariance gives left invariance at points of that set. If a translation enters the set, apply this conclusion to the inverse translation there. When both points are outside, both values vanish.

## Derivatives

Right invariance ensures that the infinite slice of each of $w,f$ is locally fixed as the finite coordinate varies, simultaneously for all infinite arguments. Near a fixed pair of parameter and finite Levi point, choose the two resulting fixed slices $w_0,f_0$. The smooth function of three infinite points

$$((u,v),x)\longmapsto w_0(x) f_0\bigl(u j_\infty(x)v\bigr)$$

recovers $q_z$ on this neighborhood upon inserting the infinite parts of $a(z),b(z)$ for $u,v$. Smoothness of the middle map is `contMDiff_affinePointsTarget`. Fixing the first two arguments proves the individual slice condition. The varying arguments are continuous, so `HasSmoothTestSlices.family` yields joint continuity and common compact support for every elliptic iterate.
