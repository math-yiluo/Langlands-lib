# Lifting a diffuse interval law to a Laurent observable

`TraceDensity.hasLaurentMoments_of_null_fibers` derives `HasLaurentMoments` for
the moments of a measurable unit-interval-valued function $q$ on a probability
space, provided all its level sets are null. The internal construction uses

$$h(z)=(1+\operatorname{Re}z)/2,\qquad s(t)=\exp(i\arccos(2t-1)).$$

The section $s$ takes values on the upper semicircle and $h(s(t))=t$.
On the circle the relation $\bar z=z^{-1}$ gives
$z h(z)=(z+1)^2/4$. The polynomial on the right has degree two, strictly
greater than the clearing exponent one.

Push the given probability forward by $s\circ q$ to a circle probability
$\sigma$. The inverse image of a singleton $\{z\}$ lies in the level set of
$q$ at $h(z)$, proving diffuseness. Use `Unit` with its point mass for the
other parameter space and take the product with $\sigma$ itself as the
parameter probability. Absolute continuity is then reflexive. Integration
against the product and the pushforward gives the prescribed moments for all
natural exponents, including zero.
