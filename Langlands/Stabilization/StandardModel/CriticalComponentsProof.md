# Proof of the determinant formulas for critical components

`criticalComponents` starts with the equivalence supplied by
`ComponentSignsStatement`. Composing its inverse with the canonical
projection of the raw sign space gives the additive map in
`ReadsDeterminants`. The kernel is computed using the zero criterion of
`signPresentation`. Surjectivity of the determinant map lets one lift
any raw vector to an element of the parameter centralizer. On that element
the unitary equivalence in
`ComponentSignsStatement` reads the labeled signs directly, so its inverse
satisfies `ReadsLabels`.

## Projecting rotations

`projection_continuous` uses the polynomial coordinates of the central
quotient map. The formula for the inverse matrix follows by applying the
same map to the inverse in the source. Composing with `rot` therefore gives
a continuous homomorphism into the ambient matrix group of the barred
realization (`cover`). Its image is the neutral group (`cover_image`):
the rotations have image the determinant kernel, this kernel is the
identity component of the parameter centralizer by `Determinants`, and
the central quotient maps that identity component onto the identity
component of the barred group. Its kernel injects, via the injective
unbarred rotations, into the kernel of the central quotient, which is the
fixed centre by `projection_kernel`; so it is finite (`cover_finite`).

Every determinant bit has additive order dividing two. Consequently the
square of any representative lies in the determinant kernel and projects
into the neutral group. Projecting the conjugation identity now gives
`PlaneAction` with the indicated signs. `component_eq` replaces the chosen
quotient representative by the projection of the matrix being evaluated.
Both give the same coset of the neutral group.

## Reading the geometric results

`TorusEllipticStatement` applied to this action gives the criterion on a
representative and the evaluation of `eWeight` on the representatives
provided by `ellReps_spec`. Lifting the raw vector gives the stated
formulas. For the connected contribution, a nonzero value would force the
neutral group to be connected with finite centre by `SigmaSupport`. The
identity would then be elliptic. Its bits are all zero, contradicting the
criterion if any double plane exists.

Finally lift a component class to the original matrix centralizer.
The regular case of `ComponentSignsStatement` detects membership in
`ell1` by precisely the same determinant bits. Transport along the inverse
unitary equivalence gives the equality of sets.
