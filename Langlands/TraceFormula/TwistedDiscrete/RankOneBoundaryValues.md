# Exponential boundary values of rank-one constant terms

Write $\omega$ for the weight of $\alpha$, $T_0+t v$ for the ray of truncation parameters and $x(t)=\omega(T_0)+\omega(v)t$. Use the boundary point $z$, density $d$ and Levi and compact measure $dY$ of `RankOneSplitIntegral`.

`HasRankOneBoundaryValue` requires $r>0$ and, for each $t>0$, the equality
$$
\sqrt{d(x(t))}\, f_P(z(x(t),y))=e^{-rt} b(y)
$$
for almost every $y$ with respect to $dY$. Here $f_P$ is the minimal constant term, and $b$ belongs to $L^2(dY)$. This condition concerns an individual constant term. It is an input to the pairing result.

Assume $\Delta=\{\alpha\}$. For a sufficiently regular base and any `IsArthurProjectionRay` with this base, `exists_exponentialTails_of_boundaryValues` gives one $k>0$ valid for every family of canonical vectors $e_j$ with locally bounded measurable rational-invariant representatives $f_j$ satisfying the boundary condition with rates $r_j$ and boundary values $b_j$. For $w_a(j)$ the orthogonal complement of the projection of $e_j$ at $a$, and $a,a'\geq 0$, the conclusion `HasExponentialTails` is
$$
\langle w_a(j),w_{a'}(l)\rangle =
\int_{\max(a,a')}^\infty e^{-(r_j+r_l)t}\langle k b_j,k b_l\rangle\,dt.
$$

By `IsArthurProjectionRay.tail_pairing` the two cutoffs reduce to the larger one. The positive direction keeps every nonnegative parameter in the range of `exists_disjointMinimalCutoff`. Apply `exists_rankOneSplitIntegral` at that parameter. Since $\omega(v)>0$, translation invariance of Lebesgue measure and the positive dilation formula on a half-line give the substitution $x=x(t)$ with Jacobian $\omega(v)$. The two square roots of the density absorb the modular factor in the inner integral. For each $t$ in the open half-line the two almost-everywhere equalities give the scalar multiple of the $L^2(dY)$ inner product. The common normalization is $k=\sqrt{c\,\omega(v)}$, where $c$ is the positive constant from the split integration formula.
