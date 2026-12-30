# Splitting the special unitary group in degree four

`PairExpansionUnitarySplittingStatement` gives geometric coordinates for the
unitary groups used in the degree-four test of the elliptic pair expansion.
It is an internal consequence of the matrix model in
`HermitianMatrixGroupScheme` and the coefficient splitting in
`HermitianMatrixGroupSplitting`.

Let $E/F$ be a separable quadratic extension with nonidentity automorphism
$c$, let $K$ be an algebraic closure of $F$, and fix an embedding $j:E\to K$
over $F$. Write $H$ for a nondegenerate Hermitian Gram matrix of size four,
$G$ for its special unitary group scheme, and $B=j(H^{-1})$. Then $G$ is
connected reductive. There is an isomorphism $e:G_K\simeq\mathrm{SL}_{4,K}$
whose geometric point coordinates $\rho$ give a faithful representation
with image exactly $\mathrm{SL}_4(K)$. The coordinates are those obtained
by applying $e$ to the corresponding rational point over $K$, taking matrix
entries in global sections on $\operatorname{Spec}K$, and identifying those
sections with $K$.

For $\sigma\in\operatorname{Gal}(K/F)$ these coordinates obey

$$
\begin{aligned}
\rho(\sigma t)&=\sigma(\rho(t)) &&\text{if } \sigma j=j,\\
\rho(\sigma t)\,B\,\sigma(\rho(t))^t&=B &&\text{if } \sigma j=jc.
\end{aligned}
$$

The two formulas come from the two projections of $E\otimes_F K$.
The first gives the splitting. When $\sigma$ exchanges the projections,
the second coordinate of $\sigma t$ is $\sigma(\rho(t))$. The defining
isometry relation between the coordinates $X,Y$ is $Y^t j(H)X=j(H)$,
equivalently $X B Y^t=B$. This accounts for the use of the inverse Gram
matrix in the displayed action law.
