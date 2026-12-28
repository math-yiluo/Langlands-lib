# Transport by the central intersection

Let \(D\) and \(E\) be endoscopic data for the same twisted matrix
L-group, with possibly different cocycles. Assume global coefficient
data over the same number field, a reductive ambient matrix model and
the diagonal Cartan condition for both endoscopic dual groups. Suppose
that each element of the ambient dual center belongs to the first
endoscopic dual exactly when it belongs to the second.

`CentralDifference.transportDiagram` carries `MatrixPairing.HasDiagram`
from \(D\) to \(E\) without changing the elliptic point, the resolution,
the character maps or the degree-one cokernel. The assertion concerns
the existence of a diagram. Its projection for \(E\) is obtained by
transporting the given projection for \(D\).

The proof derives this invariance from `Coefficient.automorphismIndices`.
For central \(z\), the commutator \(xzx^{-1}z^{-1}\) used to detect
membership in `centralLifts` is unchanged on replacing a lift by another
lift of the same Weil element. Indeed their ratio belongs to the ambient
dual group. Each endoscopic datum has a section, so one can test the
condition on all ambient lifts. The conjugation law `CentreModel.action`
puts the commutators in the ambient center. The hypothesis therefore
identifies the two subgroups of central lifts.

The kernel of `centralMap` consists of those lifts belonging to the
endoscopic dual. Thus the subgroups and the kernels defining the two
topological quotients agree. `componentEquiv` identifies their component
groups by substitution. The overlap groups also agree since an element
of the neutral fixed center already centralizes both dual groups.
Finally `CoefficientIndices.transport` composes the boundary with the
component isomorphism and precomposes the projection with its inverse.
The projection image is unchanged and exactness follows by applying
the inverse isomorphism to the middle term.
