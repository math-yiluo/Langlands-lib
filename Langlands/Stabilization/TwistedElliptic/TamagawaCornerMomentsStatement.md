# A criterion for diffuse Laurent moments on a compact open corner

`TraceDensity.CornerLaurentMomentsStatement` applies to a topological group with
a Borel measurable structure, a Haar measure $\mu$ invariant also under right
translations and inversion, and a compact open subgroup $K$ of mass one.
Suppose the Hecke corner $A$ of $K$ is commutative and finitely generated as a
complex algebra. Suppose also that for each complex algebra character $\psi$
and each real $C$ there is an $f\in A$ satisfying

$$C\operatorname{Re}((f^*f)(1)) < |\psi(f)|^2.$$

Then some $b\in A$ has $L^1(\mu)$ norm at most one, and the sequence
$\operatorname{Re}(((b^*b)^k)(1))$ for $k\ge 0$ satisfies `HasLaurentMoments`
from `TamagawaHeckePowers`. This includes absolute continuity of the parameter
probability with respect to a product having a diffuse circle factor.

This internal criterion separates the spectral part of `HasSphericalMoments`
from the choice of a local group and subgroup. Its motivation is the identity
trace on a commutative algebra. A point mass in a character representation of
that trace bounds the corresponding character in the trace square norm.
Finite generation gives finitely many coordinates for distinguishing characters.
