# The grouped finite factor of a Weil cuspidal summand

`finiteWeilPointCoordinates` composes the local Weil point comparison with
the product over the actual finite places above the lower place.
`tensorPullbackRepresentation_eq_external` identifies the finite tensor of
the completion actions with its restriction along these coordinates.

`WeilCuspidalGroupedFactorEquivStatement` is conditional, and
`weilCuspidalGroupedFactorEquiv` proves it. The setting is the cuspidal
\(L^2\) model of the Weil restriction of \(\mathrm{GL}_{r+1}\) for a finite
extension \(L/K\) of number fields in a common universe, with \(L\) having a
compact adele quotient, and a finite place \(v\) of \(K\). The model
`fullAEL2CuspidalSubmodule` and its bounded right action are formed from the
data they require: the parabolic-dynamic statement, connected reductivity of
the Weil restriction, and a central split torus whose character restriction
is injective with finite-index range. The further hypotheses are the
following.

* `R` is a cuspidal operator realization over \(L\), and the linear map
  `Ψ` sends each vector of `R` to its quotient \(L^2\) form class
  (`IsWeilFormClass`).
* `P` is the closure of the range of `Ψ` in the cuspidal subspace.
* `D` is a cuspidal spectral presentation of `R`, and every local component
  of `D` at a finite place of \(L\) above \(v\) is admissible and
  irreducible. The presentation alone supplies smooth factors and the
  restricted tensor data, so these two properties are separate hypotheses.
* `ρ` is a representation of the local Weil points at \(v\), and every
  smooth irreducible representation of that local group which occurs in `P`
  through a nonzero equivariant linear map is equivariantly linearly
  equivalent to `ρ` (local isotypy of `P` at \(v\)). The carrier of `ρ`
  may lie in any universe; isotypy is assumed for occurring representations
  whose carrier lies in the universe of the fields.

Under these hypotheses the external tensor of the components of `D` above
\(v\), pulled back through `finiteWeilPointCoordinates`, is equivariantly
equivalent to `ρ`.

The proof uses affineness and local finite type for the Weil restriction and
its adelic points. At the finite place it uses the module topology on the
completed tensor algebra. It applies `weilLocalTensor_admissible_irreducible`
to the two local
hypotheses, so the tensor of the components above \(v\) is admissible and
irreducible, hence smooth. `weilCuspidalLocalTensorOccurrence` uses the
form-class condition on `Ψ` and the identification of `P` with the closure
of its range to give a nonzero equivariant map from that tensor into `P`.
Isotypy applied to this occurrence supplies a linear equivalence with `ρ`
and its pointwise covariance. Extensionality of linear maps gives a
representation equivalence. The equality from
`tensorPullbackRepresentation_eq_external` transports that equivalence to
the external tensor action in the point coordinates.

The two elaboration blocks supply the existing occurrence and isotypy
proofs at definitionally equal types. The first aligns the auxiliary proof
arguments in the form-class map's domain. The second uses the covariance
type from the resulting occurrence. Lean's kernel checks both conversions.

The module uses Flath's finite-product decomposition theorem and restricted
tensor construction, *Decomposition of representations into tensor products*
(1979), Theorem 1 and §2, through the local tensor properties and occurrence
lemmas. Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula* (1989), Chapter I, §5, printed pp. 48–50, give the
cyclic completion coordinates. The factorization of the global intertwiner
over the places of the base field is in the proof of Theorem I.6.2 in §6.3,
printed p. 56, and the comparison (6.5) is on printed p. 57. The statement
is a derived identification in the Library's models: it results from
applying the isotypy hypothesis, which has the form of the finite-place
isotypy clause of
`GroupSchemeCuspidalRestrictedTraceFactorizationStatement`, to the tensor
occurrence.
