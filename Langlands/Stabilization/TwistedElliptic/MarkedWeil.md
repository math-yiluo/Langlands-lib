# Differences of Weil lifts at a geometric marking

Consider two matrix realizations $P,Q$ with the same Weil projection
$p$, a geometric marking $e$ satisfying `PreIndex.Related`, and an
alignment $x$ in the ambient dual group. Assume `AmbientMarking` for
$Q$. Denote the full and marked target embeddings by $j'$ and $m'$.
For each $w$ in the Weil group a **Weil difference** is a point $u$
of the full target dual torus satisfying
$$j'(u)=xgx^{-1}h^{-1},$$
where $(g,w)$ and $(h,w)$ belong to the respective endoscopic
extensions and $h$ acts on $j'$ by $p(w)$. The action `PairLift.act` is by
precomposition with the inverse action on cocharacters. This is an
internal calculation for comparing the Weil lift test of Kottwitz–Shelstad,
*Foundations of Twisted Endoscopy*, §7.1, with the Galois discrepancy
in Labesse, *Stable twisted trace formula: elliptic terms*, §IV.3.

## Existence

The endoscopic dual models provide lifts inducing the Galois actions on
the two markings. `full_action` shows that the target lift acts on the
full torus as prescribed as well. Indeed an ambient lift implementing the
full action induces the specified marked action by equivariance of the
norm. Their ratio therefore centralizes the marking and belongs to the
full torus, where conjugation by that ratio is trivial.

The source lift needs an adjustment. For $\sigma=p(w)$ the source
Weyl group contains the inverse of $e^{-1}\sigma(e)$ by the discrepancy
condition for the inverse geometric transport. Realize this Weyl element
by a source dual element and use its inverse to correct the source lift.
The resulting $xgx^{-1}$ and $h$ act alike on the marked target torus.
Their ratio lies in the ambient dual group and centralizes the marking,
so it belongs to the image of $j'$. This proves `exists_weilDifference`.

## Independence and product law

For two choices of lifts, the ratio of their target lifts belongs to the
endoscopic dual group and centralizes the marked torus, so belongs to the
image of $m'$. The conjugated ratio of their source lifts now belongs to
the full target torus. Pulling back centralization of the marking along
$x$ shows that the source ratio already belongs to the marked source
torus. This proves `weilDifference_unique`, namely that the ratio of
any two values has image in the marked target torus.

`weilDifference_mul` multiplies the two pairs of lifts and shows that
$u_v\,p(v)(u_w)$ represents the value at $vw$. Thus these representatives
satisfy the cocycle law modulo the marked torus. This argument is
pointwise and does not establish continuity of any choice of lifts.
