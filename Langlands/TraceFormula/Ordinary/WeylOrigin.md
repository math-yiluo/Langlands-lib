# Averaging the heights of rational Weyl representatives

Let $T$ be a maximal split torus and $M_0$ the associated minimal Levi.
For the Iwasawa height $H_0$ of the minimal parabolic set
$h(n)=H_0(n^{-1})$ for $n\in N_G(T)(F)$, viewed adelically.
`HasLeviRepresentatives` asks that all these inverses belong to
$M_0(\mathbb A)K$. Under this hypothesis `weylOrigin_eq` gives a
solution of the normalizer equations in `Ordinary.Truncation.Data`,
corresponding to Arthur, *The trace formula in invariant form* (1981),
Lemma 1.1, p. 10. The construction of a compact subgroup satisfying the
hypothesis is separate.

## Derivation

`height_normalizer_congr` descends $h$ to the relative Weyl group $W$.
Indeed two lifts of the same element differ by a rational centralizer
point. This gives left multiplication of their inverses by a rational
point of the minimal parabolic and hence the same height.

For $u,n$ in the rational normalizer, `height_normalizer_mul` proves
$$
 \langle\chi,h(un)\rangle =
 \langle w_n\chi,h(u)\rangle + \langle\chi,h(n)\rangle .
$$
Write $u^{-1}=m a k$ with $m\in M_0(\mathbb A)^1$, $a$ coming from
$T(\mathbb A)$ and $k\in K$. This uses the split-component decomposition
of the minimal Levi. Conjugation by $n^{-1}$ preserves the centralizer
of $T$ and thus the minimal Levi. Its restriction carries norm-one
points to norm-one points, whose contribution to the height is zero.
The conjugated torus factor contributes the logarithmic norm of the
character $w_n\chi$, by `exists_map_mul_rational_normalizer`.
Right multiplication by $k$ preserves the height.

Define `weylOrigin` to be $p=|W|^{-1}\sum_{w\in W} h(w)$ using any
representatives. Right multiplication by the image of $n$ permutes $W$.
Averaging the identity in $u$ and subtracting gives
$$
 \langle\chi,H_0(n^{-1})\rangle =
 \langle\chi,p\rangle-\langle w_n\chi,p\rangle .
$$
