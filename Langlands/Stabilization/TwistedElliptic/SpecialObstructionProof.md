# Separation and variation for a special point

The theorem `specialObstructionStatement` proves the two cohomological
steps in the vanishing argument of
J.-P. Labesse, *Stable twisted trace formula: elliptic terms* (2004),
proof of Proposition V.3.1, p. 527. It supplies the seven inputs to
`specialObstructionStatement_of_inputs`. Fix a geometric special point,
its stable model and a torus resolution \(R\). Write \(j\) for
the projection from `R.AdelicH0` to `R.ClassH0` and \(i\) for the map
from `R.AmbientH0` to `R.AdelicH0`.

## Separation

`threeToriKernelFiniteness` gives finiteness of the degree-one kernel
for the resolution's complex of three tori. The equivalence
`cokernelEquivKerOne` identifies the quotient by the full image of \(j\)
with this kernel. In `separation_iff_finite_kerOne`, finiteness of the
quotient implies finiteness of its character group since every character
takes values among the roots of unity of order dividing the group order.
Each character in `R.K₀` factors through this quotient, so `R.K₀` is finite.
The image of \(j\) is open because it contains the image of the edge map
defining the group topology. Thus every circle character of the quotient
pulls back to a continuous character in `R.K₀`. Such characters separate
the quotient, so any class on which all of `R.K₀` are trivial lies in
the image of \(j\).

## Variation

Fix an enlargement \(P\) and write \(C(a)\) for `P.classOf D a`.
`specialSpaceStatement` supplies descent, and `transporterClassStatement`
identifies the class computed by a transporter factorization with the
class assigned to its coset. For two cosets \(a,b\), `class_ratio_mem`
uses `specialCentre` to align the factorizations. By
`transporterDifferential` their computed triples have equal differentials.
Their ratio is therefore an adelic cycle whose class maps to
\(C(b)/C(a)\).

For the converse construction, `relativeClassApproximation` writes
any adelic class as
\[
  t=[c]\,[e]\,i(u),
\]
where the components of \(c\) are trivial at every infinite place and
the projection of \(e\) is the identity triple. Applying
`finiteTransporterRealization` in `Enlargement.realize_finite_cycle`
changes a transporter for \(a\) to an admissible one with the same
infinite components. Its computed triple is the original triple
multiplied by a cycle representing
\([c]\). Descent gives a coset \(b\), and `endpoint_eq_at_infinity`
gives equality of all infinite endpoints. Projecting the triples gives
\(C(b)=C(a)j([c])\). Since \(j([e])=1\), the remaining ratio is
\[
  \frac{C(b)}{C(a)j(t)}=j(i(u^{-1})),
\]
which belongs to the ambient image as required.
