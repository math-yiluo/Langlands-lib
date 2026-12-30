# Transport of inducing sections

Let $R$ be `InducingSections` for a homomorphism $i:M\to G$ and a unitary
class $\pi$ on $M$. Given an isomorphism of topological groups $e:H\to G$
and a homomorphism $j:M\to H$ with $ej=i$, `InducingKernel.pullback` gives
inducing sections for $j$ and $\pi$. It keeps the same Hilbert space and
dense submodule. The action at $h$ is the old action at $e(h)$, and the
new section associated with $v$ has value $R(v)(e(h))$. Surjectivity of
$e$ ensures that evaluation still distinguishes vectors. Multiplicativity
and the identity $ej=i$ give translation and covariance.

For second countable groups with Borel measurable structures, let $dh$
be Haar measure on $H$. For continuous compactly supported tests $g=f\circ e$,
`pullback_action` identifies the operator at $g$ with the original one at
$f$ for the pushforward $e_*dh$. This follows on each vector by change of
variables under the measurable equivalence. When $G$ is locally compact
and $dg$ is Haar measure on $G$, write $c$ for
`haarScalarFactor` of $e_*dh$ relative to $dg$. Haar uniqueness and the
integral with respect to a scaled measure give
\[
 R_{H,dh}(g) = c R_{G,dg}(f).
\]
If $R_{G,dg}(f)$ is trace class, `pullback_trace` gives trace class on
$H$ and multiplies the trace by the same $c$.

This transport is an internal step in comparing the norm-one induced
operators to full adelic actions paired with the outside factors of
Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10)
and Lemma 3.2. It requires an ambient isomorphism and makes no assumption
that the two choices of Haar measure correspond exactly.
