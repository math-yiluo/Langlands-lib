# Comparison on the centre for a common maximal torus

`Langlands.Stabilization.TwistedElliptic.commonTorusComparison` proves
[`CommonTorusComparisonStatement`](EndoscopicSpaceSteps.md) over every field
$F$ of characteristic zero. Let $i:S\to H$ and $j:S\to K$ be maximal tori in
quasi-split groups, with equal sets of geometric root–coroot pairs on $S$.

Apply [`weylComparison`](WeylComparisonProof.md) with the identity on
$S_{\bar F}$ and the identity on $S(\bar F)$. These two maps agree on points
by `GeometricRoot.atGeom_id`. Transport of pairs is the identity, so the
pair condition follows from the assumed equality. Each Galois discrepancy
acts by $a\mapsto\sigma(\sigma^{-1}a)=a$, hence belongs to the Weyl group.
The comparison gives an $F$-isomorphism $e:H\to K$ and a single
$x\in K(\bar F)$ such that for all $y\in S(\bar F)$,
\[
 e(i(y))=xj(y)x^{-1}.
\]

If $i(y)$ is central, `InnerFormTransport.commute_of_isCentralPoint` gives
commutation with $e^{-1}(x)$. Applying $e$ shows that $z=e(i(y))$ commutes
with $x$. Thus $xz=zx=xj(y)$, and left cancellation gives $e(i(y))=j(y)$.
The same $e$ works for every such $y$.
