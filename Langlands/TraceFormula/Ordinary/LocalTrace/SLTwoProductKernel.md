# The kernel for arbitrary two-copy Cartan Schwartz tests

Let $G=\mathrm{SL}_2(F)$ in the nonarchimedean Cartan model and let $Z$
be its center. Use the pushforward $\nu$ of Haar measure $dg$ to $G/Z$.
For $h$ in `ProductSchwartz` define
$$
 K_h(x,y)=\int_{G/Z} h(xu,uy)\,d\nu(u),\qquad
 K_h^T=\int_{G/Z} K_h(y,y)u_T(y)\,d\nu(y),
$$
where $u_T$ is the indicator of the Cartan truncation set. These are
`productKernel` and `productTruncatedKernel`. The characters of the two
copies cancel on simultaneous central translation. The first integrand
therefore descends, and the second descends by central invariance of
conjugation and of the cutoff. For $h=f\otimes\overline g$, the definition
of $K_h^T$ reduces to `truncatedKernel` on the pair.

`integrable_productKernel` proves absolute convergence at every pair
$(x,y)$. On pulling back to $G$, both marginal maps preserve Haar measure.
The order-three radial estimate of `SLTwoSchwartzKernel` therefore bounds
the integral using `norm_productSchwartz_le`. Translation on the diagonal
then gives $K_h(y,y)=\int_G h(x,y^{-1}xy)\,dg(x)$.

`productTruncatedKernel_integral` proves absolute convergence of the
truncated diagonal at every real $T$ and identifies its value with the
continuous linear functional `productCutoffIntegral`. For this, use the
product of Haar measure in $x$ and its restriction to the compact cutoff
in $y$. Both $x$ and $y^{-1}xy$ have marginal measure equal to Haar
measure times the mass of the cutoff, by left and right invariance. The
same radial estimate and `continuousDensity_product` give continuity in
$L^1$ for the density $h(x,y^{-1}xy)$ with this product measure. Moving
the indicator into the integrand allows Fubini on $G\times G$. Pulling
back the outer quotient integral gives precisely this integral.
