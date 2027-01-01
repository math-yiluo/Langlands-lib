# Proof of elliptic toral transport

`endoscopicPairTransport` obtains the model and geometry clauses from
`endoscopicTorusModel` and `endoscopicTorusGeometric`. For an elliptic
special datum, `ellipticTorusTransport` gives the elliptic torus, the
transporter with both Galois discrepancy conditions, and identification
in the commutative case. Unpacking membership in the torus image gives
$x$. Apply `toralTransportDescent` to the original special point and the
first discrepancy condition to get descent and rationality at $x$. This
step needs no specialness of the transported point. When the given point
already lies on a specified torus, `endoscopicTorusDescent` applies directly.

`endoscopicPair_iff_identification` projects the universal identification
clause out of `EndoscopicPairStatement`. Conversely, adjoining that clause
to the model, geometry and direct descent results just proved recovers
`EndoscopicPairStatement`. `SpecialData.hasIdentifiedTorus_of_commutative`
uses the geometric transporter itself to witness the pointwise condition
for an elliptic special datum with commutative stable centralizer.
