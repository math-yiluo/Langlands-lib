# Common exponent lists from scalar split orbits

For standard parabolics $Q,R$ and a set $A$ of functions on $G(\mathbb A)$,
`FiniteScalarOrbits fam Q R A` asks for a finite-dimensional complex space of
functions on the positive split component of $R$ containing all the functions
\[
 a\longmapsto (\varphi_Q)(a g), \qquad \varphi\in A,\quad g\in G(\mathbb A).
\]
Here $a$ is mapped into the ambient group and the constant term and action
are unnormalized. Both the form and the base point vary independently.

`finiteScalarOrbits_iff_orbitListAt` identifies this condition for $Q=R$ with
the existence of a common finite list of exponents and a common polynomial
degree bound for the $Q$-constant terms. The equivalence applies when each
form is the evaluation of a continuous rationally invariant function.
Neither condition is asserted for an arbitrary family of such forms.

* `OrbitListAt.finiteScalarOrbits` gives more in the forward direction from
  lists. For $Q\le R$, the list at $R$ bounds these scalar functions at $Q$.
  The proof uses `constantTerm_mem_splitOrbitSpace` for the constant term of
  $\varphi_R$, then transitivity to identify this with $\varphi_Q$.
* `FiniteScalarOrbits.orbitListAt` only needs the continuity of the constant
  terms. It treats them as one function $v(\varphi,g)=\varphi_Q(g)$.
  By `finiteDimensional_transpose`, its translates span a finite-dimensional
  space. Indeed, evaluation at $a$ belongs to the dual of the common scalar
  space, and applying that functional to each scalar orbit gives the
  translate of $v$ by $a$. The span is stable by the representation law,
  and its elements are continuous in $g$ by induction on the span.

The simultaneous decomposition adapts the coordinate argument in
`AdelicAutomorphicExponentDecompositionReduction` to this one function on
pairs. A basis of rational characters and the positive split section give
a continuous parametrization of the translations by a real vector space.
`exists_exponentPolynomial_decomposition` decomposes $v$ with a single
finite set of complex coordinate parameters and one degree bound.
Pullback along the linear map `basisCoordinates` preserves the bound.
The section recovers the original split element from its logarithm, and
`complexParameterPairing_basisParameter` identifies the exponential factor.
Evaluating at each form and numbering the finite set gives `OrbitListAt`.
This argument yields no bound on the dimension of the space of forms itself.
