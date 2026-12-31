# Central Cartan Schwartz tests on two copies of SL₂

For the nonarchimedean field and uniformizer of `SLTwoCartanSchwartz`,
write $G=\mathrm{SL}_2(F)$ and $Z=Z(G)$. `Uniformizer.ProductSchwartz`
uses the product of the Cartan weights, the sum of the two Cartan levels
and the character $\zeta\times\zeta^{-1}$ on $Z\times Z$. This is the
two-copy version of the explicit Cartan decay model. The construction
`schwartzTensor` applies the central tensor lemma from `Products` and
has value $f(x)\overline{g(y)}$ at $(x,y)$.

For a general test $h$, `norm_productSchwartz_le` proves
$$
 |h(x,y)|\leq p_{2r}(h) d_r(x)d_r(y),
$$
where $d_r$ is `radialDecay` and $p_{2r}$ is the product Schwartz
seminorm of order $2r$. Indeed both $1+n(x)$ and $1+n(y)$ are at most
$1+n(x)+n(y)$ for the Cartan level $n$. Taking powers gives precisely
the bound on the reciprocal polynomial factors. The seminorm is continuous
by restriction from the ambient Schwartz space.

For maps $x,y$ from a measure space and a complex multiplier $a$,
`continuousDensity_product` assumes measurability of the weighted
evaluations and integrability of $d_r(x)d_r(y)|a|$. Applying the bound
to a difference of tests proves continuity into $L^1$ by the majorant
criterion of `SchwartzPassage`. `productIntegral` uses this continuity
and linearity of integration to give a continuous complex linear functional
on the entire product test space.
