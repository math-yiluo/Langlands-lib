# The radial equation after relative truncation

`Langlands.Stabilization.Spectral.TruncatedRadialStatement` connects the coroot equation in `CorootRadial` with the split coordinates in `RelativeTailSplit`. It is a derived, pointwise statement.

Fix induction data, a maximal split torus and generic cocharacter, the relative root reflection data, and the compactness and restriction hypotheses for Arthur truncation. Let $S$ be any subset of the simple roots and $Q$ its index in the associated standard family. Take an Iwasawa compactness witness for $Q$ with the same compact subgroup $K$. Let $\Lambda$ be relative truncation at $S$ with arbitrary parameter $T'$. Suppose the frame $X$ and the basis $(v_j)$ in relative coroot coordinates satisfy `CorootHeightEquation` for this index and witness.

For any `RepresentsEigenrow` with representative $f$ and eigenvalue $s$, put $\psi=f_Q$. Write $u_b$ for `heightSection` of $\psi$ at `corootHeight` of $b$. For $y=(m,k)\in M_Q(\mathbb A)^1\times K$, let $z(y)=j_Q(m)k$ using the Levi inclusion. With $a(b)$ the relative split adelic point and $\delta(b)$ the relative split coordinate density, define

$$
\phi(b,y)=\sqrt{\delta(b)}\,(\Lambda f)(a(b)z(y)).
$$

The assertion gives automorphy witnesses for $u_b$ such that, for every $b,y$,

$$
(\Lambda u_b)(z(y))=\phi(b,y),\qquad
(\Lambda (L_X u_b))(z(y))=s\phi(b,y)+
\sum_j\left.\frac{d^2}{dt^2}\phi(b+tv_j,y)\right|_{t=0}.
$$

Here $L_X$ is `sliceEllipticAction` for the norm-one tangents of the frame, applied using the smoothness part of the witnesses. The derivatives are in the real parameter $t$ with $y$ fixed.

The first identity comes from transitivity of constant terms and the split transformation law of truncation. For the second, the finite exponential-polynomial expansion supplied by `CorootHeightEquation` on each line permits differentiation of finite linear combinations of sections. Neither identity asserts convergence in an operator norm.
