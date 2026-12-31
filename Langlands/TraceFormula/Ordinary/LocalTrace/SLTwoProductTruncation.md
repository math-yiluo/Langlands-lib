# Unfolding the kernel on the two-copy Cartan Schwartz space

Use the nonarchimedean group, uniformizer and measures of
`SLTwoProductVolume`. Write $\ell$ for the positive height step, $E$ for
the elliptic integral and $B_a$ for the discriminant-weighted split
integral with multiplier $a$. Let $u_T$ be the Cartan cutoff and $w_T$
its integral along a translated diagonal torus (`orbitalCutoff`).
For every test $h$ in `ProductSchwartz` and lattice point $T$,
`productTruncatedKernel_eq_unfolded` gives
$$
 K_h^T=E_T(h)+\tfrac12 B_{w_T}(h),\qquad
 E_T(h)=\int_{G_{\rm ell}\times G}h(x,y^{-1}xy)u_T(y)\,dx\,dy.
$$
Here $K_h^T$ is the integral of the kernel diagonal in `SLTwoProductKernel`.

The proof first holds $T$ fixed. The elliptic density with cutoff admits
the order-five majorant restricted to the cutoff set. The split functional
`productSplitCutoff` uses the torus window decomposition
$$
 B_{w_T}=\frac{2|T|}{\ell} B_1+(B_1-B_v)+B_{e_T}.
$$
The error satisfies $0\leq e_T\leq v$, so `continuousDensity_productSplit_mul`
applies to it. Integrability of each term permits splitting the integral.
This realizes both sides of the unfolding as continuous linear maps.
Every character of the center is smooth by finiteness, using the description
by roots of unity. The dense span theorem `eq_of_heckePair` thus reduces
the identity to `truncatedKernel_eq_unfolded` on Hecke pairs.

For the limit, `tendsto_productEllipticCutoff` uses absolute convergence of
the full elliptic integral and eventual inclusion of each fixed conjugating
element in the Cartan cutoff. On the split side `orbitalCutoff_hasConstantTerm`
applies directly to the density of $h$ using the unweighted and volume-weighted
integrability bounds. Combining the two expansions and restricting the region
filter gives `productTruncatedKernel_hasConstantTerm` for every $\delta>0$,
with coefficient
$$
 \texttt{productConstant}(h)=E(h)+\tfrac12(B_1(h)-B_v(h)).
$$
If the constant on the lattice is unique at regularity parameter one,
`productDistribution_eq_correctedConstant` identifies the selected constant
minus $B_1(h)/2$ with the signed volume formula `productDistribution` for
$0<\delta\le 2$. The restriction on $\delta$ allows use of the same region
filter for uniqueness.
