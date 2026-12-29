# Finiteness of the twisted endpoint morphism

`finiteTwistedEndpoint` proves `FiniteTwistedEndpointStatement`. Fix a
quasi-semisimple rational point $p$ for $\theta$ and put
$\sigma=\operatorname{Int}(p)\circ\theta$. Write $J$ for the full fixed
subgroup of $\sigma$ and $J^\circ$ for its identity component. For a given
enlargement $j:G\to H$ with subgroup $a:A\to H$, the proof constructs a
homogeneous quotient $Q=H/A$ and a finite morphism $f:Q\to G$ satisfying

$$f(\pi_Q(j(x)^{-1}))=x^{-1}p\theta(x)$$

on every relative test scheme. Inversion converts the right coset
projection into the left coset presentation used for the endpoint.

## The full centralizer quotient

For $C=G/J$, the map $\delta_\sigma(x)=x\sigma(x)^{-1}$ has the same
fibers as $\pi_C$ on every test scheme. Equality at $x,y$ is equivalent
to $\sigma(x^{-1}y)=x^{-1}y$. Effective epimorphism descent gives a map
$r_0:C\to G$. The reverse implication in the fiber comparison makes
$r_0$ a scheme monomorphism by `mono_desc_of_fiber_iff`.

`delta_baseChange` checks scalar extension of this map on representatives
using the multiplicative point equivalence for base change. Over the
algebraic closure, quasi-semisimplicity supplies a preserved Borel pair.
`EndpointOrbit.closed_delta` gives closed image for the orbit map, hence
also for the descended map by surjectivity of the quotient projection.
`closed_immersion_of_closed` checks equivariance for the quotient action
and the twisted action by lifting a point locally to $G$. The quotient is
smooth and reduced, and its rational points over the algebraic closure are
translates of the identity coset. The homogeneous closed immersion criterion
therefore applies to the base-changed monomorphism.

`full_immersion` descends finiteness along the faithfully flat quasi-compact
extension to the algebraic closure. The resulting proper monomorphism is a
closed immersion. In `full_orbit`, right translation by $p$ gives the closed
immersion $r$ satisfying $r(\pi_C(x))=x p\theta(x)^{-1}$.

## A finite cover and the enlarged quotient

`finite_tower` pulls back a map $G/M\to G/J$ along $G\to G/J$. The tower
isomorphism identifies the pullback with projection $G\times (J/M)\to G$.
Finiteness of $J/M$ gives finiteness of this projection, which descends
along the quotient cover. `finite_neutral` applies this with $M=J^\circ$
using the finite component quotient from `ComponentCompactProof`. Thus
$D=G/J^\circ$ is finite over $C$.

The restricted left presentation of $Q$ has fibers given by the stable
centralizer. `desc_endpoint` takes a local lift of the identity map of the
quotient. The twisted endpoint agrees on overlaps because left multiplication
by a stable centralizer element preserves it. Descent produces $f$, and
pulling back this cover proves its formula for arbitrary representatives.

Since $J^\circ$ lies in the stable centralizer, `cover_quotient` descends
$\pi_Q\circ j$ to $d:D\to Q$. The inverses of local lifts from the left
presentation show that a surjective cover factors through $d$, so $d$ is
surjective. In `finite_of_full`, checking on $G$ identifies $f\circ d$ with
$D\to C\xrightarrow{r}G$, a finite morphism. The map $f$ is separated and
locally of finite type. `isFinite_of_surjective_precomp` now gives its
finiteness. This uses scheme covers throughout and does not require
surjectivity of the quotient projection on adelic points.
