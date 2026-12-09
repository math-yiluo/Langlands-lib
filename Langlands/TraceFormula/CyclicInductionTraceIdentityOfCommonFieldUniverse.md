# Cyclic induction trace identity over independent field universes

`CyclicInductionTraceIdentityOfCommonFieldUniverseStatement` reduces
`CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uE, uV, uW}`
to the instance with both number fields in `Type uF` and the same two
representation universes `uV` and `uW`. It assumes the fundamental lemma,
the supercuspidal cusp-form matching statement and the generic unitary
nonvanishing lift statement with all their universes specialized to `uF`.

The reduction is internal to the formalization of the trace identity in
Henniart–Herb, §§7.7 and 8.10–8.13. The proof uses
`HeckeCharacter.exists_algEquiv_baseUniverse` to replace the extension field
by an isomorphic algebra in the universe of the base field. The algebra
equivalence conjugates the cyclic generator, preserves unramifiedness at
infinite places and identifies the two fibres of finite places. Arithmetic
pullback preserves the unitary central character and the supercuspidal
component at the first place. The induced equivalences on local
representations preserve distinctness of the conjugate classes there and
preserve irreducibility and admissibility at the second place.

The common-universe identity now applies to the transported cuspidal data.
`HasCyclicInductionTraceIdentityAt.of_upperArithmeticComap` brings the result
back to the original extension, including the comparison for arbitrary
local Haar measures and the weak-induction property of every lower
summand.
