# Localization orders for orthogonal groups

Let \(G\) be connected reductive over a field \(F\) of characteristic
zero. The Galois action on its algebraic fundamental group is trivial
in each of the following cases.

* `trivial_of_evenOrthogonal` assumes a geometric isomorphism with the
  identity component of the split orthogonal group on \(m\) hyperbolic
  planes, with \(m\geq 3\).
* `trivial_of_oddOrthogonal` assumes a geometric isomorphism with the
  split odd special orthogonal group on \(m\) hyperbolic planes and one
  line, with \(m\geq 2\).

In the odd case the connectedness theorem in characteristic zero
identifies the group with its identity component. In both cases take
the diagonal maximal torus of that component and a root datum for it.
The computations `OrthogonalMatrix.corootQuotientEquiv` and
`OddOrthogonalMatrix.corootQuotientEquiv` identify the quotient of the
cocharacter lattice by the coroot span with \(\mathbb Z/2\mathbb Z\).
The assertion follows from `trivial_of_geometricCoroot`.

## Even scalar forms

For a nondegenerate scalar quadratic form on \(F^{2m}\), with
\(m\geq 2\), `evenOrthogonalIso` constructs the geometric isomorphism
for the determinant-one subgroup. First split the full isometry group
over the algebraic closure by `OrthogonalMatrix.nonempty_splittingIso`.
Formation of the identity component commutes with this change of base.
The resulting split component is semisimple, so semisimplicity descends
to the identity component over \(F\).

The identification of this component with the determinant-one group
uses `semisimpleComponentKernelIso`. In a smooth affine group with
semisimple identity component, a homomorphism to a separated commutative
group scheme kills that component by `semisimplePerfect` and the
annihilation of the derived subgroup. Conversely, if the kernel is
connected, it maps into the identity component. The two inclusions
identify the represented subgroup functors. Apply this argument to the
reduced norm restricted to the scalar isometry group, using
`reductive_scalarEven_normOne` for connectedness of the kernel.

For \(F\) a number field and \(m\geq 3\),
`shaOrder_of_evenSpecialOrthogonal` now gives `HasShaOrder` whenever
\(G\) is isomorphic over \(F\) to this determinant-one group. It
combines the trivial action criterion with the scalar Hasse principle
`hasse_of_specialOrthogonal`. The rank restriction in this last step
comes from the even coroot calculation.
