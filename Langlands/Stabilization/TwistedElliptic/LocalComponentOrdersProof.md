# Local orders of components

Let \(I\) be a smooth affine group over a number field \(F\). The two orders
at a place \(v\) count the cosets reached by \(I(F_v)\) and the geometric
cosets fixed by the absolute Galois group of \(F_v\).
`LocalComponentBounds` gives positivity, finiteness and an injection from
the first set into the second. The argument for equality outside a finite
set uses the adelic image of the component projection \(\pi:I\to Q=I/I^\circ\).

## From an open adelic image to local lifting

`eventually_surjective` uses compactness of \(Q(\mathbb A_F)\) and
openness of the image of \(I(\mathbb A_F)\). The complement of the image
is compact and excludes the identity. The open sets
\(U_v=\{b:b_v\ne 1\}\) cover this complement, since the local projections
separate adelic points of an affine scheme. Choose a finite subcover
indexed by \(S\). For \(v\notin S\) and \(x\in Q(F_v)\), form the adele
with value \(x\) at \(v\) and identity everywhere else by
`AdelicGroupPoints.exists_atPlace_eq_of_eventually_one`. It lies in none
of the chosen sets. Its adelic lift projects to a lift of \(x\) in \(I(F_v)\).

## From lifting to equality of orders

Take \(K=F_v\) and a geometric component fixed by the absolute Galois
group. Choose a representative \(x\in I(\overline K)\). The fppf quotient
identifies the kernel of \(\pi\) on every field with the image of the
identity component (`ker_componentProjection`). Since each conjugate of
\(x\) represents the same coset, \(\pi(x)\) is fixed.

`descend_fixed` views an affine point of \(Q\) as a homomorphism from its
coordinate algebra over \(F\). Each value of a fixed point belongs to the
image of \(K\hookrightarrow\overline K\) by the infinite Galois fixed-field
theorem. Restrict the codomain to this image and invert the inclusion there
to obtain a point of \(Q(K)\). This works over the original field of
definition \(F\) of the group throughout.

At a place of local surjectivity, lift this descended point to \(y\in I(K)\).
Then \(x y^{-1}\) belongs to the kernel over \(\overline K\), so \(y\)
represents the prescribed coset. This proves `toFixed_surjective_of_lifting`.
Together with `toFixed_injective`, it gives a bijection and hence equality
of the two natural cardinalities. `hasLocalOrders_of_open_range` combines
this with the bounds at every place.

## The component projection

`localComponentOrders` applies the argument to the fppf quotient
`ComponentCompactProof.componentQuotient` by the identity component.
The quotient is finite over the field, hence affine. The same module
supplies compactness of its adelic points (`compactSpace_quotient`) and
openness of the adelic projection (`isOpenMap_map`), which implies that
its range is open. This proves `LocalComponentOrdersStatement` for every
smooth affine group over a number field.
