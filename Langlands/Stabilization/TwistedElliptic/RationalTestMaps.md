# Maps on tests for a rational alignment

`TorusResolution.Alignment.TestMaps` records the data used to compare
factorizations for the change of base point of Labesse, *Stable twisted trace
formula, elliptic terms*, IV.2.1, p. 513. It concerns the original groups,
tori, and covers, before choosing either central enlargement. The isomorphisms
are natural families on schemes over the geometric adelic test scheme as in
`TestMatching`.

The group map identifies the two stable subgroups. The torus and quotient
squares, the ambient cover square and the lift from the stable cover to the
ambient cover commute on every test. On geometric adelic points, the
actions on the covering tori and quotient are those prescribed by the
alignment. In particular, applying the lift square on these points gives
`TestMaps.covers`.

Put $h=i(k)w$ with $k$ the adjustment from the alignment. On the tests
in `Enlargement.Corresponds`, the group map must be $\operatorname{Int}(h)\psi$.
The condition `gal` compares this map evaluated with structure map $p$
with the same map evaluated with structure map $p$ followed by the Galois
map on the test scheme. Conjugation by the pullback of
$d_\sigma=h u_\sigma\sigma(h)^{-1}$ takes the latter evaluation to the former.
`TestIso.Matches.gal` uses this identity for local parts. Conjugating a part
by $d_\sigma$ amounts to conjugating the enlarged point by its image.
[`RationalGeometric.discrepancy`](RationalBasePointProof.md) identifies that image with the discrepancy of the
adjusted base point using equivariance of the diagonal inclusion.
