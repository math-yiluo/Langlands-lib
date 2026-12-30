# Counting classes by descent of intertwiners

`specialDiscrepancyCount` proves `SpecialDiscrepancyCountStatement` from
`SpecialMeasureReduction`. The reduction `DiscrepancyCount.of_finiteCount`
in `DiscrepancyLevel` sorts all eligible cochains by a locally constant
geometric central factor and a finite Galois level. On each slice it removes
the central factor, checks the resulting defects on test algebras and
transports a single change of cochain back to the original class. The
finite-level argument below supplies the countability input for each slice.
The proof includes cochains without an ambient trivialization and uses no
special-space measure comparison.

## The finite-level assertion

`DiscrepancyCount.finiteCount` concerns a connected reductive group $I$ over a
number field $F$, a finite Galois extension $K/F$ and a family $x_i$ of
cochains on $\Gamma=\operatorname{Gal}(K/F)$ with values in
$I(K\otimes_F\mathbb A_F)$. Write $A=\mathbb A_F$. The action on the tensor
product acts on the field factor. The defect of $c$ is

$$
\delta_c(\sigma,\tau)=c_\sigma\,\sigma(c_\tau)\,c_{\sigma\tau}^{-1}.
$$

For every pair $c=x_i$, $d=x_j$ the hypothesis is that
$\delta_d z=z\delta_c$ after every scalar extension, for every group point $z$
over the extended ring. A function $f$ on the indices has countable range if
it takes equal values whenever a single $z\in I(K\otimes_F A)$ satisfies

$$
d_\sigma=z c_\sigma\,\sigma(z)^{-1}\qquad (\sigma\in\Gamma).
$$

This intermediate result is derived for the special discrepancy problem.
The use of a family allows the class function to remember information outside
$I$, provided that each such change of cochain preserves its value.

## Descent and openness

Let $R$ be a finite type $F$-algebra and allow $c,d$ to take values over
$K\otimes_F R$. Put $C=F[I]$ and $B=(K\otimes_F R)\otimes_F C$. The element
$Z\in I(B)$ from the second factor is universal. An algebra map out of $B$ is
determined by its restriction to $K\otimes_F R$ and the image of $Z$
(`evaluate_ext`). It suffices here to assume the defect identity for $Z$ in
$B$ (`Compatible`).

`twistAction` acts on the scalar factor by $\sigma$ and sends $Z$ to
$d_\sigma^{-1} Z c_\sigma$. The composite for $\sigma$ after $\tau$ sends
$Z$ to

$$
(d_\sigma\sigma(d_\tau))^{-1} Z(c_\sigma\sigma(c_\tau)).
$$

The identity $\delta_d Z=Z\delta_c$ reduces this expression to the one for
$\sigma\tau$. The identity at $(1,1)$ gives the action of $1$. In particular
the construction works for cochains whose value at $1$ need not be $1$.

The action fixes $R$, giving a map $j:R\to D$ to the fixed subalgebra of $B$.
`GaloisDescent.SemilinearAlgAction.descentAlgEquiv` identifies
$K\otimes_F D$ with $B$ compatibly with $j$. The pullback calculation in
`form_square` therefore identifies the base change of $\operatorname{Spec}j$
along $\operatorname{Spec}(K\otimes_F R)\to\operatorname{Spec}R$ with the
projection with factor $\operatorname{Spec}C$. This projection is smooth and
geometrically connected by the coordinate isomorphism for $I$. Smoothness
descends along the faithfully flat quasi-compact cover, and geometric
connectedness descends along a surjective morphism. Geometric connectedness
implies that every fiber of $\operatorname{Spec}j$ is nonempty. The source
is locally of finite type over $F$ by smoothness over the finite type base.
With these hypotheses `form_open` uses
`ComponentCompactProof.adelic_open` and the homeomorphisms between scheme
points and algebra maps. Thus the image of $D(A)\to R(A)$ is open, where
$R(A)$ denotes the space of $F$-algebra maps $R\to A$.

Two properties of this image suffice.

* If $c,d$ agree at $p:R\to A$, evaluation at $Z=1$ over $p$ is equivariant.
  Restricting it to invariants gives a map $D\to A$ over $p$ by
  `TensorGaloisPoint.mem_range_includeRight_iff`. This proves `diagonal`.
* Any lift of $p$ to $D(A)$ extends by the descent isomorphism to an
  equivariant map $B\to K\otimes_F A$. If $z$ is the image of $Z$, then
  $d_\sigma^{-1} z c_\sigma=\sigma(z)$ after specialization at $p$.
  Rearranging gives the required simultaneous intertwiner in `image_intertwines`.

## Coordinates for the family

Choose finite algebra generators of $C$ and a basis of $K/F$. Evaluate the
generators on every cochain value and expand each tensor in that basis.
This gives finitely many functions $w_t$ from the index set to $A$. Equip
the index set with the topology induced by the tuple $w$. It is second
countable by `Global.adeles_secondCountableTopology`.

Take $R$ to be the $F$-subalgebra of functions on **pairs** of indices generated
by the functions $w_t$ of either input. Evaluation at $(i,j)$ gives $p_{ij}$.
For each fixed $i$, the map $j\mapsto p_{ij}$ is continuous, as shown by
induction over the generated algebra in `sample_continuous`.

Evaluation maps jointly detect equality. This property persists after
tensoring over $F$ with any algebra by taking coordinates in a vector space
basis (`Joint.tensor`). `lift_points` uses the expansions in the basis of $K$
to lift the generator values through the injective map from $K\otimes_F R$
to the product of the $K\otimes_F A$. The generator condition extends to the
whole coordinate algebra. This produces cochains $c,d$ over $K\otimes_F R$
which specialize at $(i,j)$ to $x_i,x_j$. Joint injectivity persists on
further tensoring with $C$, so the hypothesis applied to each pair after
this extension proves the identity on $Z$ (`family_compatible`).

Finally `count_specializations` takes a countable dense set of indices. For
each $i$, the preimage under $j\mapsto p_{ij}$ of the open image above
contains $i$ and therefore meets that dense set. Every such $j$ has
$f(j)=f(i)$ by the simultaneous intertwiner. The image of the dense set thus
contains the entire range of $f$.
