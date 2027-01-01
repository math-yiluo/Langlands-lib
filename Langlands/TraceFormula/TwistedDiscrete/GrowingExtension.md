# Pure growing terms and their two radial extensions

This deduction connects the scalar construction in `RaySection` with the
rate count on a rank-one Arthur projection ray. The input function $f$ is
locally bounded and rational-invariant. It need not belong to the ambient
Hilbert space. `HasPureRankOneTerm` prescribes its normalized minimal
constant term at each strictly positive ray coordinate $u$ as $e^{tu}b$,
with equality almost everywhere in the boundary variable. The normalization
includes the square root of the density and the common factor $k$ of
`GrowingBoundaryValues`.

`RepresentsRayExtension` specifies an ambient Hilbert vector by its
norm-one pullback. Its representative is the extension formed from $cf$
and the periodized radial correction with multiplier $g-c$. It must be
locally bounded and rational-invariant. `HasPureRankOneTerm.profile`
calculates the new normalized constant term as $g(u)e^{tu}b$, using the
pointwise boundary formula for the extension and the scalar action on
boundary $L^2$ vectors.

Take the first extension with $c=1$ and $g$ the smooth cutoff, and the
second with $c=q-t^2$ and exterior multiplier $M_{q,t}g$ from
`RadialMultiplier`. The pair of profiles is then exactly the cutoff mode
and its shifted radial Laplacian. For the corresponding vectors $e,w$,
`RepresentsRayExtension.defect` places $w-(q-t^2)e$ in the initial tail
space. Indeed, subtraction gives the periodization of a minimal tail
section. Its local boundedness and invariance follow from the two
representatives. `IsMinimalTailSection.mem_orthogonal` applies by
disjointness of the high chamber translates.

`exists_pureRankOneBound` assumes relative rank one, a compact open finite
level inside the chosen maximal compact and a spanning frame. It chooses
a base threshold guaranteeing an Arthur projection ray, the uniform
profile pairing and disjointness. Each sufficiently high ray then has a
single positive normalization factor $k$ and constants $C\ge 0$, $l\in
\mathbb N$. For a finite family with common real threshold $q\le r^2$,
$r\ge 1$, nonzero boundary vectors and distinct rates of positive real
part with $|t_j|\le r$, the estimate is

$$
\#I\le 8\,\operatorname{rank}(x\mapsto\sum_j x_j b_j)+Cr^l.
$$

The proof invokes `IsArthurProjectionRay.growingBound` with the preceding
profiles and defect. It assumes that the two explicit extensions are
represented, the first has the indicated finite level, and the second is
the weak frame image of the first. It does not establish those analytic
properties of the extensions.
