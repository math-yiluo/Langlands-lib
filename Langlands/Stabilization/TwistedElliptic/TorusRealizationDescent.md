# Descent of a geometric maximal torus embedding by conjugation

Let $F$ be a number field, $K=\bar F$, $H$ quasi-split over $F$, and
$t:U\to H$ a maximal torus over $F$. Let $S$ be another $F$-torus with a
$K$-isomorphism $\varphi:S_K\to U_K$. Write $j=t_K\circ\varphi$.
`TorusRealization.descend_embedding` assumes that for each $\sigma$ in
$\operatorname{Gal}(K/F)$ some $g_\sigma\in H(K)$ satisfies

$$
j(\sigma y)=g_\sigma\,\sigma(j(y))\,g_\sigma^{-1}
\qquad (y\in S(K)).
$$

It gives an $F$-homomorphism $i:S\to H$ and a $K$-automorphism $e$ of $H_K$
with $i_K=e\circ j$. The witness for $e$ is an inner automorphism. The
conclusion records only the automorphism and the equality of morphisms,
which suffice for transporting a root datum.

This is the case of Kottwitz, *Rational conjugacy classes in reductive
groups*, Duke Math. J. 49 (1982), Corollary 2.2, p. 788, in which the image
of the geometric embedding is already defined over $F$. The proof uses the
regular element argument of Lemma 2.1, p. 787. The registered source is
`kottwitz-1982-rational-conjugacy-classes` (SHA-256
`ec03ca86863460971ac845f2b3b85b5e046eed6e307419496027a15951ee95e3`).

## Proof

`TorusTransfer.exists_fixed_power` supplies a positive exponent $N$ for
$H$. It incorporates the passage to a simply connected cover of the derived
group and Steinberg rationality. For this $N$,
`TorusTransfer.exists_rationalPoint_pow_stronglyRegular` supplies $p\in S(F)$
such that, for $w=j(p)$, the centralizer of $w^N$ on every test scheme over
$K$ lies in the image of $t_K$. This order of the two choices ensures
regularity of the power used in the rationality theorem.

The point $p$ is Galois fixed by `TorusTransfer.fixed_section`. Thus
$w=g_\sigma\sigma(w)g_\sigma^{-1}$ for every $\sigma$. The conjugacy class
of $w$ is Galois stable. By `maximalTorusBaseChange`, $t_K$ is maximal.
Applying the conclusion of `exists_fixed_power` to $w$, $t_K$ and the
centralizer containment gives $x\in H(K)$ with $xw^Nx^{-1}$ Galois fixed.

Fix $\sigma$. By `TorusTransfer.commute_discrepancy`, the element
$c=g_\sigma\sigma(x)^{-1}x$ commutes with $w^N$. Apply the centralizer
containment to $\operatorname{Spec} K$ to see that $c\in t(U(K))$. In
particular it commutes with $j(\sigma y)$ for every $y\in S(K)$
(`commute_image`). Substituting $x=\sigma(x)g_\sigma^{-1}c$ and using the
assumption on $g_\sigma$ gives

$$
xj(\sigma y)x^{-1}=\sigma(x)\,\sigma(j(y))\,\sigma(x)^{-1}
=\sigma\bigl(xj(y)x^{-1}\bigr).
$$

The first equality is `conjugate_eq_of_commute`. This proves Galois
equivariance of $\operatorname{Int}(x)\circ j$ on geometric points.
Since $S$ is smooth and affine and $H$ is affine,
`descends_of_geom_equivariant` in `SpecialCentralDescent` descends the
homomorphism to $F$, giving the required $i$.
