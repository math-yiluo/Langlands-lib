# The class differences at exceptional elements

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, volume II,
X.8.1, p. 1241, after (3), and X.8.5, p. 1247, proof of (1), use the geometric
reduction in opposite directions. `OrbitalCoefficientsStatement` records
these two steps for one triplet and one level.

`GeometricSide` chooses an occurrence in a `Descent.GeometricCoefficients.System`.
The group, twist and omitted compact subgroups agree with the adelic model,
and the origins of the omitted twisted units belong to the subgroups in
these coordinates. The comparison of adelic tests with the invariant test
quotient is supplied. The VI.5.4 coefficients are `Input.invariant` and
`System.AE`. The locus left over by the reduction is a set of stable
semisimple classes, with equality off that set as input. In the twisted
application one uses the reduction of VII.3.5. The formulation also allows
the ordinary central classes.

`JordanPoint` specifies a representative \(\gamma\) in the class and a
unipotent \(u\) in its twisted centralizer at each displayed place. Unipotence
is tested by nilpotence of the matrix minus the identity in every algebraic
matrix representation. `OrbitalCoefficients` takes the normalized orbital
forms at \(u\gamma\) as input, with finite expansions of both distributions
in the same forms. These are the expansions from VI.2.3(ii) and VI.5.4
used on p. 1247. The construction of the integrals and identification of
the test spaces, levels and character normalizations are external to this
calculation.

The class term is the sum of the differences of the coordinates times
these orbital values. `difference` sums the terms by `finsum`. On the
joint local kernel, evaluated with all other factors arbitrary, each term
vanishes. For the converse, `Independent` assumes linear independence for
each remaining class on the tests with outside units annihilating all
other remaining classes. This includes the ability to isolate the class.
On such tests at most one class contributes. These two arguments require
no finiteness of the entire locus. If the sum vanishes on all tests with
outside units, the two coefficient vectors agree at each remaining class
and the two distributions agree on every class. Identifying the sum with
the trace formula difference on general tests requires the separate
regrouping and support inputs of VI.6.11.
