# Local quasi-semisimplicity of adelic endpoints

`Langlands.Stabilization.TwistedElliptic.OrbitalEndpointQuasiSemisimpleStatement`
states the following local property. Let $F$ be a number field, $G$ a connected
reductive group over $F$, $\theta$ an automorphism and $p\in G(F)$ such that
$\operatorname{Int}(p)\circ\theta$ preserves a Borel pair over an algebraic
closure. Then the same condition holds at every finite and real place for the
diagonal adele of $p$. It also holds at all these places for any endpoint
$\delta$ of an adelic coset with respect to $\theta,p$.

This is the quasi-semisimplicity part of
[`AdelicEndpointLocalStatement`](AdelicEndpointLocalStatement.md), generalized
to cosets for any group scheme map $i:I\to G$ over $F$.
[`HasEndpoint`](AdelicCosets.md) is a hypothesis. No existence of endpoints
for arbitrary $i$ is asserted.

The generality follows from two observations. A Borel pair over $\bar F$
extends along an embedding into an algebraic closure of the completion.
Also, an fppf cover admitting a representative of the coset can be lifted
along the geometric point of the adele spectrum given by that algebraic
closure. The endpoint equation then gives geometric twisted conjugacy,
which transports the preserved pair. This statement makes no assertion
about conjugacy over the completion itself or the set of places of good
reduction.
