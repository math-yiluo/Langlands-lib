# Cancellation in one fibre

Arthur, *A stable trace formula I. General expansions*, §9, (9.4) and
pp. 117–119, 126–129, fixes the projected endoscopic tuple before forming
an orbit sum. `LeviFibre` records data on such a fibre. Its index `Λ`
labels the ambient parameters over the tuple. `L` fixes the local
auxiliary groups, embeddings and representatives for all the parameters.
The maps `X` realize the [restricted transfers](LeviRestriction.md).
The subspace `W` of stable orbital coordinates contains their images.
A stable form on `W` may in particular be a stable distribution for a
singular input or a spectral one. `evaluate` composes the form with
the transfer, using its membership in `W`.

`OrbitCancellationStatement` uses the arithmetic, splitting and
classification hypotheses of [LeviObstruction](LeviObstruction.md).
The abelian group `T` gives positions for the parameters. `shift`
represents (9.3) in that group. The compatibility assumption is only
needed for a locally corresponding tuple. It supplies local component
characters with the ambient pullback and the [comparison inputs](LeviTranslation.md)
for the actual restrictions, using the **same** characters. The variable
`z` ranges over the intersection of the globally fixed centres on the
simply connected side. The local shift is its inclusion into each of
these centres. One z-extension `C` and one list of restricted Levi
terms are used throughout.

If any local correspondence fails, all the transfers vanish. When
every local correspondence holds, the product of the component
characters on representatives descends to a nontrivial character $\psi$
of (9.3), and translation by $a^{-1}$ multiplies the normalized factors
and transfers by $\psi(a)$. In both cases the sum of evaluations of
any fixed stable form on the forward translates is zero. This result
uses a full orbit indexed by the group. Freeness, the construction of
the action and invariance of the projection are separate issues treated
in [LiftOrbits](LiftOrbits.md).
