# Relative gauge ratios from quotient integration and torus additivity

`RelativeGaugeRatioReductionStatement` is an internal implication.
It takes four inputs, all in the same universe.

* `GroupScheme.TorusAdditiveInvariantStatement` computes differences of
  additive invariants of tori across morphisms with finite kernel, given
  the Galois module of characters trivial on the image.
* `CentralTamagawaIntegrationStatement` gives the adelic integration
  identity for a central torus kernel with connected Tamagawa measures.
* `CocenterIntegrationStatement` gives the identity for a simply connected
  derived subgroup with strip covolume one and torus quotient, using the
  connected Tamagawa measures upstairs and on the quotient.
* `GaugeQuotientStatement` converts compatible integration into additivity
  of dimension and eventual additivity of the corrected logarithmic
  volumes of gauge levels.

The conclusion is `RelativeGaugeRatioStatement` in `RationalGaugeLevels`.
For equal dimensions and isomorphic geometric character modules it gives
simply connected derived covers with levels of one common dimension.
The quotient of the two original volumes divided by the quotient of the
two cover volumes tends to the quotient of the two positive connected orders.

## Origin of the reduction

For a level of dimension $d$ and a strip covolume $v$, pair $d$ with the
germ of `GaugeLevel.logFactor` at the filter of sufficiently large finite
sets of places. Denote this pair by $W$. Take connected orders as the
covolumes except on simply connected derived covers, where the comparison
calls for covolume one. Use fixed choices of levels on tori.

For a z-extension $Z\to H\to A$, let $C=H_{\rm der}$ and $T=H/C$.
The two quotient sequences suggest

$$ W(Z)+W(A)=W(H)=W(C)+W(T). $$

The kernel of $Z\to T$ lies in the finite central intersection of $C$
inside $H$. The characters of $T$ trivial on $Z$ identify with the
characters of $A$ by descent. Thus the torus input should identify
$W(T)-W(Z)$ with $W(U)$ for any torus $U$ having the geometric character
module of $A$, including its Galois action. The cocenter of $A$ is one
such torus. For a second group with the same character module the same
$U$ works. Subtracting cancels this common contribution. The dimension
coordinate then gives the required equality for the two covers, which
also cancels the additive unit ball terms in the logarithms. This is the
reason to expect the implication. The statement makes no assertion about
the individual limits for the covers.
