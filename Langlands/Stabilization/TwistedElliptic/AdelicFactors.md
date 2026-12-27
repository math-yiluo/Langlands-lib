# Factoring a geometric adelic representative

`Langlands.Stabilization.TwistedElliptic.AdelicFactors` derives `AdelicPair.nonempty_factors`
for every invariant representative in an adelic pair. Its inputs are
`WideCentralProductCoverTorusStatement` and maximality of the enlarged stabilizer torus
among closed tori in the enlarged stabilizer. The two applications of the decomposition are
the specializations described in `WideCentralProductCoverTorus`, motivated by the connected
enlargement in Labesse (2004), IV.2, pp. 513–514. This module assumes both inputs.

Let \(P\) have ambient group \(H\), enlarged stabilizer \(A\), central torus \(Z\) and
embeddings \(j:G\to H\), \(a:A\to H\). For a test point \(y:U\to H\), `local_product`
pulls back multiplication \(Z\times G\to H\) along \(y\). It uses the two projections of the
resulting point of the product to express \(y=w j(g)\) after an fppf cover, with \(w\) in
the image of \(Z\). The three covering conditions follow by base change. If \(y\) is in
\(A\), then \(w\) also belongs to \(A\), so \(j(g)\) does. By `P.restrict`, \(g\) comes
from \(I\). This proves `local_stable_product`. The same restriction and `P.intersection`
give the inclusions of the images of \(I\) and of the enlarged stabilizer torus in \(A\).

`ambient_decomposition` uses the decomposition hypothesis with the whole group \(H\),
the factor \(G\) and the maximal torus of \(H\). `stable_decomposition` uses the subgroup
\(A\), the factor \(I\), the open immersion \(I^\circ\to I\) and the specified maximal
torus inside \(A\). The cover square identifies the resulting projection with `P.stableCover`.

For a point \(x\) satisfying `P.Invariant`, the map
\(\delta(\sigma)=x({}^\sigma x)^{-1}\) takes values in the range of \(a\) on geometric
adelic points. Its local constancy follows from the open Galois stabilizer of \(x\) in
the sense of `AdelicCoefficient.exists_open_fix`. Choose a decomposition for each **value**
in this range, then compose both factor functions with \(\delta\). Their local constancy
is automatic. Together with the ambient decomposition of \(x\), these functions give
all the fields of `AdelicPair.Factors`.
