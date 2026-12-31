# Half shift of the full intertwining weight

`galleryHalfShift` acts on a chamber family $J$ by
$$
  J_S(d)\longmapsto\frac{m_S(x+d/2)}{m_S(x)}J_S(d).
$$
The parameter space is the real dual of a Levi space, in coordinates for the imaginary axis. This is the relative half shift used for the canonical normalization in Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2.

`GalleryHalfStatement` gives a local comparison for a root set on that Levi space. Use a set $A$ of representatives outside $P$ for the restricted root lines as in `GalleryIndex`. Suppose $m_S=c_S^2$ on each chamber, $c_P$ is locally constant and nonzero at $x$, and the relative multipliers have a factorization `GalleryFactors` with factors $C_r$ at $x$. For a smooth family germ $B$ suppose the raw family satisfies
$$
 J_S(d)=\frac{c_S(x)}{c_S(x+d)}B_S(d)
$$
near zero. Then $J$ and its half shift are smooth family germs. The latter agrees as a germ with `muNormalize` using rank-one functions $C_r^2$. Every weighted limit of $B$ is also the weighted limit of the half shift.

The comparison is derived by the same cancellation as in `RootCorrectionStatement`. For each changing line the correction to $B$ is $C_r(t/2)^2/C_r(t)$ with $C_r(0)=1$, so its derivative at zero vanishes. This version uses the full chamber weight in the formula and only requires the rank-one factors locally.
