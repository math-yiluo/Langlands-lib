# Compact bounds for the chart coordinates

This is the compactness argument in the reduction of stable refinement to
inertia. Write $K=\overline F$, $X=G(\mathbb A_F)$ and
$T=C(X,\mathbb A_F)$. The universal adelic point of
`InnerStabilizerClosedProof` is a point of $G$ over $T$. Its specialization
at $\delta\in X$ is $\delta$.

`chart_tensor` extends the universal point to $K\otimes_F T$, applies
the geometric group isomorphism of the chart, and multiplies by the image
of its origin. Naturality of `GeometricTransport.transport` under scalar
extension gives the prescribed image `D.phiAdelic δ` on evaluation at
$\delta$. In particular each chosen affine coordinate of this image is the
evaluation of a single tensor in $K\otimes_F T$.

`tensor_bound` uses induction on tensors. For $k\otimes a$ take the
singleton $\{k\}$ and the compact image $a(\Omega)$. If the images of
$k\otimes 1$ and $1\otimes a(\delta)$ belong to the valuation subring,
then so does their product. For sums, take unions of the two finite sets
and of the two compact sets, using closure of the valuation subring under
addition. `coordinate_bound` starts with empty sets for no coordinates
and repeats this union argument over the selected coordinates. The resulting
sets work for every extension field, test homomorphism and valuation
subring satisfying the indicated integrality tests.
