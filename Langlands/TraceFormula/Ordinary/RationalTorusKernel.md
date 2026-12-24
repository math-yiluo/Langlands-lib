# Infinite projection on a rational split torus

For a group scheme \(M\) over \(\mathbb Q\), `infiniteKernel` consists of
the points of \(M(\mathbb A)^1\) with trivial infinite component.
`isOpen_infiniteKernel` proves that this subgroup is open in the norm-one
group when \(M\) is a split torus. This lets a compact set of norm-one
representatives be covered using just finitely many infinite components.

The argument uses the product decomposition of ideles in
`Global.RationalIdeleSignExtension`. Near the identity the real component
is positive and the finite part belongs to the open subgroup of integral
units. The latter has absolute value one. For an idele of absolute value
one, the usual absolute value of its real component must then be one,
so positivity makes the component itself one.

Apply this calculation to the finitely many coordinate characters of a
splitting of \(M\). Each gives a norm-one idele by the definition of
`normOneSubgroup`. Naturality identifies its infinite component with the
coordinate of the infinite projection. Their simultaneous triviality
implies triviality of the projection by the split torus point equivalence.
The kernel thus contains an identity neighborhood, as required.
