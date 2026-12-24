# Transporting adjoint weights under a change of matrix realization

This is a sufficient condition for `Satake.Intertwines`, derived from
the adjoint action on the root spaces used for the partial factors in
Arthur, *A stable trace formula I. General expansions*, §3, (3.7).

`Adjoint.WeightEquiv` consists of a complex algebra equivalence of the
ambient matrix algebras that identifies the two ambient dual groups,
together with a compatible isomorphism of the fixed centres identifying
the two weight characters. It applies in particular to conjugation by
a normalizing matrix when these conditions hold.

The equivalence carries the matrix adjoint action to the corresponding
action on the target algebra by multiplicativity. To transport a Lie
algebra vector, `map_lie` takes the image of a curve through the identity
and computes its derivative using the continuous linear map underlying
the algebra equivalence. The equations for the simultaneous eigenspace
then transfer by the identification of the centres and characters.
Repeating this argument for the inverse gives `WeightEquiv.onSpace`,
a complex linear equivalence of the two adjoint weight spaces.

Suppose the matrix algebra equivalence carries \(g z\) to \(g'z'\),
where \(g,g'\) are lifts of Frobenius and \(z,z'\) belong to the fixed
centres. The adjoint action of \(z\) on the source space is multiplication
by the source character evaluated at \(z\), and likewise for \(z'\).
`WeightEquiv.intertwines` uses multiplicativity of the adjoint action to
compare these two scalar multiples of the Frobenius actions. When the
two character values give the prescribed imaginary twists,
`Satake.intertwines_of_weightEquiv` yields the required local intertwining.
