# Smooth extension of weighted traces on a finite level

`GallerySmoothStatement` concerns the common Levi models of `GalleryModels` over a nonarchimedean local field. Assume a split component of the parameter Levi, `GalleryCompact`, a root set $R$ with Levi space $a$, and a `GalleryArrangement` with vertices $J(S)$ and parameter coordinates $L$. Fix a chamber $P$ and normalized pairs $D_S$ from $J(P)$ to $J(S)$. Write $N_S(x)$ for the completed unitary at $Lx$, and $m_S(x)$ for the intertwining weight there.

Let $V$ be a finite-dimensional subspace of the completed base model consisting of images of vectors in the original model. Suppose the test operators $I(x)$ are unchanged by orthogonal projection onto $V$ on either side. For a fixed order $n$ in `WithTop ℕ∞`, assume their matrix coefficients between vectors of $V$ are $C^n$ in $x$. Then the weight $W(x)$ of the trace chambers
$$
 d\longmapsto\operatorname{tr}\bigl(N_S(x)^{-1}N_S(x+d) I(x)\bigr)
$$
is $C^n$ on the whole real parameter space. For $a$ equal to the central space it is $\operatorname{tr}(I(x))$.

On the dense open common regular locus, let $B_S(x,d)$ denote the same expression with the raw intertwiners in place of $N_S$. Both $B$ and the corrected chambers
$$
 \frac{m_S(x+d/2)}{m_S(x)} B_S(x,d)
$$
are family germs in $d$ at zero. The corrected chambers have weighted limit $W(x)$ there. These limits determine $W$ among continuous functions. The trace-class assertion for the products of `rawInv`, `raw` and the test holds everywhere, with the raw inverse interpretation on the regular locus as in `GalleryRegularStatement`.

This is a finite-level version of the comparison in `GalleryTraceStatement`, motivated by Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2. `SmoothAxisStatement` handles regularity in the test parameter separately from analyticity in the displacement. The scalar comparison uses `GalleryTwistsStatement` and `GalleryHalfStatement`. Application to a particular Schwartz transform requires verification of the level and matrix coefficient hypotheses.
