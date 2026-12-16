# Component groups with continuous translations

`Langlands.Topology.componentCongruence` equips the setoid used for
`ConnectedComponents` with a proof of compatibility with multiplication.
For $G$ a group with a topology, assume `SeparatelyContinuousMul G`,
meaning that all left and right translations are continuous. If $w,x$
are in one component and $y,z$ are in one component, first translate the
former pair on the right by $y$, then the latter on the left by $x$.
This places $wy,xy,xz$ in a single component.

`ComponentGroup G` is the quotient group for this congruence. Its
underlying quotient is definitionally `ConnectedComponents G`.
`componentProjection G` sends an element to its component, and
`componentMap f hf` is induced by a continuous group homomorphism $f$.
It sends the class of $x$ to that of $f(x)$.

`ComponentGroupStatement` asserts the following properties.

* The projection $q_G:G\to\pi_0 G$ is surjective with kernel the
  connected component of the identity.
* Let $f:G\to H$ be a group homomorphism that is a quotient map of
  spaces, where both groups have continuous translations. If the identity
  component of $G$ is open, then the sequence
  $\ker f\xrightarrow{q_G|_{\ker f}}\pi_0 G\to\pi_0 H\to 1$ is exact.
* If $g:G\to B$ is a surjective group homomorphism with open preconnected
  kernel, there is a unique group isomorphism $e:\pi_0 G\to B$ satisfying
  $e(q_G(x))=g(x)$ for every $x$.

These are internal criteria for passing to component groups in the
comparison of local Picard functors with their discrete quotients.
Separate continuity suffices because translations preserve components.
This accommodates Zariski topologies on geometric points, where joint
continuity for the product topology would be an additional condition.
