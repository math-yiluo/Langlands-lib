# Central points of the auxiliary group and the enlargement

`enlargementCentre` proves `EnlargementCentreStatement` from
`TransporterInputs`. Its three conclusions locate central factors in the
connected enlargement of Labesse, *Stable twisted trace formula, elliptic
terms*, §IV.2, pp. 513–514.

## From geometric commutation to a centralizer

Write \(M\) for the stable model and \(b\) for a geometric point of
\(Z(J_q)\). By `QuasiSplitChart.commute_I_of_centerJ`, \(b\) commutes
with all geometric stable points. To see that it centralizes the whole
stable model, compare the two morphisms from \(M_{\overline F}\) to
\(G^*_{\overline F}\) given by multiplication by \(b\) on the two sides
of the inclusion. Smoothness gives a reduced source and the target is
affine. The identification `M.geometric` and `hom_ext_rationalPoints`
therefore give equality of these morphisms.

`StableModel.mem_centralizer_of_centerJ` evaluates this identity on an
arbitrary test over \(\overline F\) using `baseChangePointsEquiv`. This
extends the argument of `StableModel.commute_diagonal_centerJ` in
`CriterionCentral` to all such tests. In particular \(b\) centralizes the
toral centralizer inside \(M\), so `TorusResolution.centralizes` places
\(b\) in the image of the maximal torus of \(G^*\).

## Passing to the enlargement

Let \(j:G^*\to H\) be the inclusion and \(A\) a subgroup functor of \(H\)
containing the added torus. `Enlargement.centralizer_of_comap` shows that
if \(x\) centralizes \(j^{-1}A\), then \(j(x)\) centralizes \(A\).
Indeed, after an fppf cover an element of \(A\) has the form \(zj(g)\).
The added torus lies in \(A\), so \(g\in j^{-1}A\). Now \(j(x)\) commutes
with \(j(g)\) and with the central factor \(z\). The equality descends
along the covering epimorphism.

Apply this argument over the geometric adeles first to the whole group
and then to the enlarged stable subgroup. The first application preserves
centrality of every central geometric point. In the second, the inverse
image is the original stable model by `Enlargement.restrict`, so the
diagonal image of \(b\) centralizes the enlarged stable subgroup.
