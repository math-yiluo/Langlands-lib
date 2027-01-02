# One-variable factors for the twisted spectral estimate

For $P|_\alpha Q$ with $\alpha$ positive for $P$, write
$M_{P|Q}(\lambda)=\Phi(\langle\lambda,\alpha^\vee\rangle)$ on a finite block.
`adjacentNorm Φ t` is $\|\Phi'(it)\|$ in the operator norm from the source
block for $Q$ to the target block for $P$. Differentiation is complex, in a
direction pairing to one with $\alpha^\vee$. A real derivative along the
imaginary axis would introduce the factor $i$. The intended $M$ is the full
standard global operator, including the global normalizing scalar. The
definition makes sense for any family of bounded maps. To use it for the
formula one must separately show regularity at the evaluation points and
identify the family with the restricted global operator.

`AdjacentBounds D g` collects the one-variable estimates in
`SpectralProductBoundStatement` together with Borel measurability. At a fixed
finite level, take $j=(\pi,\tau)$, $D_j=1+\lambda_\pi^2+\lambda_\tau^2$,
and $g_{ji}$ the corresponding `adjacentNorm` for wall $i$. The predicate
requires nonnegative measurable factors and, for each wall, natural exponents
$N_i,b_i$ and a nonnegative real $B_i$, independent of $j$, such that
$$
h_{ji}(t)=\frac{g_{ji}(t)}{(1+|t|)^{N_i}}\in L^1(\mathbb R),\qquad
\int_{\mathbb R}h_{ji}(t)\,dt\le B_i D_j^{b_i}.
$$
Here $dt$ is Lebesgue measure, transported to $i\mathbb R$ by $t\mapsto it$.
A positive constant in the source also satisfies this weak sign convention.
The definition does not need countability, a lower bound on $D$, or a
nonempty tuple. It gives no estimate by itself.

The definitions package the convention of Finis, Lapid and Müller,
`finis-lapid-muller-2011-spectral-absolute`, SHA-256
`86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`,
pp. 177 and 179 (§§2.2–2.3), Proposition 1 (3.1), p. 183, and §5.2,
pp. 188–189, as used by Müller and Wakatsuki,
`muller-wakatsuki-2607-18870-v3`, PDF SHA-256
`4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`,
Theorem 11.1, pp. 15–16 after (11.2). In §5.2 the roles of source and
target in the displayed logarithmic derivative are reversed relative to
(3.1). The norm here follows (3.1) directly.
