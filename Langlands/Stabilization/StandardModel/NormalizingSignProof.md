# The normalizing product and the ordinary spectral sign

`normalizingSign` proves [NormalizingSignStatement](NormalizingSign.md).
It derives the line limit from [RootOrderStatement](RootOrder.md) and
`Inputs B`. The comparison also uses [SpectralSignStatement](SpectralSign.md),
the adjoint sign hypothesis and the two root counts in `Comparison`.

## Limits on the regular line

Write $j^*$ for `B.dual j`, $b_j$ for the slope at `B.root j`, and
$n_j$ for the dimension of the $\mathrm{SL}_2$ factor. The lemma `along`
restricts the limit of each quotient to $z\mapsto b_j z$. This map tends
to zero at zero and preserves the punctured neighbourhood filter because
`B.regular j` gives $b_j\ne 0$. Thus each quotient has the same limit as
in its own variable, even when $b_j\ne b_{j^*}$.

For $j^*\ne j$, let $a_j$ and $c_j$ be the total order and leading
coefficient of the shifted product for $j$. The order equality
`B.adjoint j` allows `RootOrder.Quotient` to give the limit
$$
 p_j=(-1)^{a_j}\frac{c_{j^*}}{c_j}.
$$
Here `B.dimension j` identifies the two shift ranges, so
$a_{j^*}=a_j$. Each $c_j$ is nonzero by `Finset.prod_ne_zero_iff` and
`Factor.nonzero`. Hence $p_jp_{j^*}=1$ by cancellation of the coefficient
ratios and $((-1)(-1))^{a_j}=1$, including for negative
orders. The definition `paired` assigns $p_j=1$ at fixed indices.
The lemma `cancel` applies `Finset.prod_ninvolution` to these limiting
values to obtain $\prod_j p_j=1$.

At a fixed index, `RootOrder.SelfDual` applies by `B.equation` and
positivity of $n_j$.

* For even $n_j$ the limit is $\varepsilon_j(1/2)$. In the symplectic
  case `central_sign` also applies `RootOrder.Quotient` to the same
  factor on both sides. Its coefficient ratio is one, so uniqueness of
  the limit gives $\varepsilon_j(1/2)=(-1)^{a_j}$. In the other case
  `Inputs.orthogonal` gives one. Thus the limit is negative exactly on
  `minus B` among these indices.
* For $n_j=1$ the limit is $(-1)$ raised to the order at one. By
  `Inputs.pole` this order is $-1$ if there is a nonzero invariant vector
  and zero otherwise. The negative signs here are exactly `ordinary B`.
* For odd $n_j>1$ the limit is one.

Write $H^-$ for `minus B` and $H^0$ for `ordinary B`. The function
`contribution` multiplies $p_j$ by the two signs recording membership
in these sets. The lemma
`product` multiplies the limits with `tendsto_finsetProd`, cancels the
paired product and filters each sign product to its negative terms.
This gives the limit $(-1)^{|H^-|}(-1)^{|H^0|}$ of `value B`.

## Counting the roots

In `comparison`, uniqueness identifies the supplied limit $r$ with this
product. Write $I_w(\Phi)$ for `inversions Φ w`. Every indexed root lies
in $I_w(\Phi)$ by `B.inverted`, so summing the given fibre sizes of
$H^-$ yields $|H^-|=\sum_{\alpha\in I_w(\Phi)}\mathrm{mult}(D,\alpha)$.
The given bijection sends $H^0$ onto $I_w(\Psi)$, so its sign is
`rootSign Ψ w` cast from $\mathbb Q$ to $\mathbb C$. Consequently
$$
 r=\left(\prod_{\alpha\in I_w(\Phi)}(-1)^{\mathrm{mult}(D,\alpha)}\right)
 s^0_\psi(w).
$$
The second clause of `SpectralSignStatement` now gives
$r\,\varepsilon'_\psi(u)=\varepsilon_\psi(x_s)s^0_\psi(w)$, with
`leviSign D` as the Levi sign and the chosen adjoint character evaluated
at `ψ.proj s` as the ambient sign.
