# Rational fibres of the ordinary elliptic parameter

`MW.ellipticLabel` restricts the ordinary prenorm construction of `mwPrenormRealization` to rational elliptic points, including singular ones. It uses Labesse (2004), III.3.2–6, pp. 501–502, and the stable parameter of Mœglin–Waldspurger (2016), vol. 2, VII.1.1–2, pp. 749–756. `ellipticLabel_eq` identifies the result with the parameter of **any** ordinary prenorm at the point. The choice of prenorm drops out by `MW.parameter_eq` and `prenorm`. In particular this agrees with the map on stable classes characterized in `MWPrenormRealizationStatement`.

Two rational elliptic points have the same label exactly when they are stably conjugate. The label is therefore injective on every stable representative system. On a fibre even the predicate of having a specified special endpoint is constant, by transport in both directions. The construction does not require any such endpoint to exist.

## Counting a single fibre

Fix rational representatives $\Gamma$, stable representatives $S$ and a class map $r$ as in `EllipticClasses`, and let $p\in S$. The equality above places $r(p,k)$ in the rational fibre of $\chi(p)$ for every $k\in D(I_p,G;F)$. The map `onKernel` keeps this actual rational representative. For any $q$ in the fibre,

$$\#\{k:r(p,k)=q\}=j(q).$$

Indeed the inclusion into the full fibre of $r$ is injective. For a lift $(p',k)$ of $q$, stable conjugacy gives $\chi(p')=\chi(q)=\chi(p)$ and uniqueness in $S$ forces $p'=p$. `onKernel_card` applies `RationalBlocks.fiber_card` to this bijection.

## Measures and sums

`rationalValue` sums the rational terms of Labesse V.1.2 over **all** representatives with a prescribed label. `rationalValue_eq_block` proves

$$\sum_{q\in\Gamma,\ \chi(q)=\chi(p)} M.\mathrm{term}(\omega,f,q)
=\frac{1}{\widetilde\iota_G(p)}\sum_{k\in D(I_p,G;F)} M.\mathrm{kernelTerm}(r,\omega,f,(p,k)).$$

This refines the first regrouping in V.2.1, p. 525. The rational series is summable by `rationalExpansion`. The fibre count allows division by $j(q)$ on each lift. The stable index formula in `RationalBlocks.tildeIota_eq` then identifies the summands with the stable terms, whose sum is the indicated rational block. All volume factors, orbital integrals and averages use the original measures. `hasSum_rationalValue` regroups the whole rational series by the parameter map, with zero on an empty fibre. The total here is before multiplication by the Jacobian $J(L)$.
