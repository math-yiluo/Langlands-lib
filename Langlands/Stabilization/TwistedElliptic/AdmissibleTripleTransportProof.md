# Proof of the pointwise triple criterion

`AdmissibleTriple.inputs_iff` applies `endoscopicPair_iff_identification`
to the `torus` field and regroups the remaining fields of `Inputs` into
`TransportInputs`.

For necessity, `identified_of_equivalent` extracts the identification
from the comparison of relative class groups in `AdmissiblePair.Carries`.
The torus of the triple is elliptic, and its alignment contains the target
point. This direction uses no auxiliary input package.

For sufficiency, `exists_of_identification` starts with the prescribed
identification by $y$. The special pair at its target supplies specialness.
`SpecialData.exists_of_special` equips that point with auxiliary data,
using enlargement and measure. The special pair comparison gives a
transport on relative classes and hence ellipticity of this datum. The
restriction hypothesis now provides an aligned resolution at the same
point. Rewriting the target point in the original identification permits
`SpecialData.carries_exists` to transport the character directly along $y$
to that aligned resolution. Pair equivalence gives its ellipticity.

The helper `aligned` restricts this character by continuity. It builds
an endoscopic pair on the specified torus, uses `descent_exists` and the
root and space hypotheses to realize its marked endoscopy, and records
the conorm of the torus point. `endoscopicPairTransport` supplies geometry
and direct toral descent, so `rational_of_descent` gives rationality.
This constructs the triple with the prescribed data.

`extension_iff` combines the two directions. Finally
`admissibleTripleTransport` applies the criterion with
`SpecialData.hasIdentifiedTorus_of_commutative` for the commutative case.
