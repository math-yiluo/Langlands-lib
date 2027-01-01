# Central Hecke operators in the compact picture

Fix a vertex of `GalleryModels` for a connected reductive group over a nonarchimedean local field. Let $Z$ be a closed central subgroup in the common Levi. Suppose the base twist on the inducing representation acts on $Z$ by the smooth unitary character $\zeta$. Use two-sided Haar measures on the ambient group and on $Z$ with a compatible measure on the quotient, as in `FixedLevel`.

`GalleryHeckeStatement` gives a compactly supported continuous lift of each central Hecke test $f$ and a compact open subgroup $J$ inside the Iwasawa compact such that $f$ is bi-invariant under $J$. For every such $J$, the fixed space $V$ is independent of the real parameter $t$, finite dimensional and contained in the image of the original compact model in its completion. Write $P$ for orthogonal projection onto $V$.

For any compact lift $\phi$ of $f$ let $T_\phi(t)$ be its integrated action in the completed induction. The operator
$$
I(t)=P T_\phi(t) P
$$
is real analytic in operator norm on the full parameter space and satisfies $P I(t)=I(t)P=I(t)$. Whenever $t$ belongs to `centralDirections`, the operator $I(t)$ equals $T_\psi(t)$ for every compact lift $\psi$ of $f$. The extension outside this subspace may depend on the lift.

This is a finite-level consequence of normalized induction and the central quotient integral. It supplies the operator family for the trace of the weighted operator in Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2. The restriction on the parameters uses the central character calculation in `GalleryCentral`.
