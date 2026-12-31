# Central integration on one-place rectangles

`LocalSlice` specializes `HasSlice` to local sets $U,V,W$ in the source,
target and kernel, viewed inside the three adelic groups. The projection
maps $U$ into $V$. Every point of $V$ has a lift whose kernel translates
belong to $U$ precisely for parameters in $W$.

Suppose $1\in W$ and the sets are measurable. Write the three measures as
products as in `OnePlaceProduct`. Thicken $U$ by a measurable outside set
$C$. For an outside target point $a$ in the projection of $C$, choose a
lift in $C$. Its weight is the mass of those outside kernel elements which
translate this lift into $C$. Set the weight to zero off the projection.

The proof of `LocalSlice.integral` tests `CentralSequence.Integrates` on
the indicator of this rectangle. By uniqueness of the decomposition at the
chosen place, the average vanishes unless the local target point belongs
to $V$ and the outside point lies in the projection of $C$. For a point in
this product use the two specified lifts. The local lift lies in $U$ since
$1\in W$. Local and outside elements commute, so the preimage under kernel
translation is the product of $W$ and the set defining the outside weight.
Its mass is the product of their masses. Integrating first in the outside
variable gives `fibreFactor`. This computation uses a measurable average of
the original indicator and only pointwise equalities for the chosen lifts.

If the integration identity uses the source measure scaled by $b$, it follows
that $b$ times the local mass of $U$ times the outside mass of $C$ equals
`fibreFactor` times the local mass of $V$. The same factor works for different
local subgroups whenever $W$, $C$, the kernel decomposition and the outside
target measure are unchanged.
