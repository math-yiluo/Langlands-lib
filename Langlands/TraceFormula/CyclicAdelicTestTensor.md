# Adelic tensors with prescribed lower-place factors

For a number-field extension \(L/K\), a factor at a finite place of \(K\)
can be given as a product of tests at the places of \(L\) above it.
`extendUpperTests` uses this family at selected places and the supplied
exterior tests elsewhere.

`archimedeanFiniteTensor` is the adelic function
\(g \mapsto c(g_\infty)\,b(g_f)\) for an arbitrary complex function \(c\)
on the archimedean group and a compactly supported finite test \(b\).
For a smooth compactly supported kernel it is the adelic test tensor,
by definition (`adelicTestTensor_eq_archimedeanFiniteTensor`). The
general form also covers archimedean factors that are convolutions of
two kernels.

`archimedeanFiniteTensor_extendUpperTests` applies the finite adelic
tensor formula to the extended family. It splits the finite product into
places over the selected set and the other exceptional places. The first
part regroups into products over the fibres of restriction of places.
`cyclicTestExterior` includes the second part, the archimedean factor
\(c\) and the characteristic function of the integral subgroup outside
the exceptional set.

The upper-field adelic comparison is a continuous multiplicative
equivalence. `cyclicAdelicTensor` uses it to pull a tensor back as a
continuous compactly supported function on the Weil adelic group.

`exists_positiveCyclicTestExterior` includes the finitely many places
where the given adelic matrix is nonintegral in the exceptional set.
At each exceptional place it uses the characteristic function of the
left translate of the compact open integral subgroup by the matrix
component. `cyclicTestExterior_eq_archimedean`
evaluates the exterior at a point where these finite factors and the
integral tail have value one.

`cyclicLowerTestFactor_atPlace` uses the finite-place projection
comparison to evaluate each grouped factor on the lower adelic
component. For three distinct lower places,
`archimedeanFiniteTensor_eq_threePlaceTensor` gives the product of the three
lower-place factors and the exterior function. Varying the prescribed
upper tests varies only the corresponding lower-place factors.

The exterior is invariant under insertion at each selected lower place.
The adelic Weil comparison is multiplicative, and the projection
identities in `WeilFinitePlaceProjection` show that the insertion has
identity archimedean and exterior finite components.

This construction uses `GlobalizationTensor.finiteTest` and applies it
to the upper-field tensors used for the split-place choices in
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), Chapter 1, proof of Proposition 2.7.
