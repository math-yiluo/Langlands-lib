# The ordinary character of a unitary class at a level

The local parameter in Arthur, *A stable trace formula I. General
expansions*, §3, pp. 38–39, is a unitary class of the height subgroup with
the specified central character. When the inducing Levi equals the ambient
group the local term uses the ordinary trace. This module constructs that
trace for the level tests of `ProjectedTests` using the central quotient.

For a level $L$ of a central datum, `Domain` is the group of points at the
selected places whose height belongs to the adelic central height image.
`centre` is the part of the prescribed central subgroup supported at those
places, inside `Domain`. Closedness and continuity of the character follow
by pulling back along extension by the identity. Centrality follows by
applying restriction to the commuting products after extension.
`Unitary` consists of `UnitaryClass` values on `Domain` whose character on
this subgroup equals `L.character`. No temperedness condition is imposed.

For the action assume finite type locally on the affine group. Second
countability follows from second countability of the point groups at the
completions, the finite product and passage to a subgroup. `Measures`
supplies local compactness of the domain, Haar measures on it and the
central subgroup, right invariance of the central measure and a compatible
quotient measure. This fixes the normalization used to compute the action.

`action` restricts `UnitaryClass.centralAction` to `L.space`. Given a compact
lift of the test, `action_eq` computes the action by integration against that
lift. `traceable_iff` shows that trace class of this action for each test is
equivalent to the existence of one traceable compact lift per test.
Assuming this condition, `ordinaryTrace` uses the weighted trace with
identity weight to obtain a complex-linear functional. `ordinaryTrace_eq`
proves traceability and equality with the `UnitaryClass` character for every
compact lift of the given test. Traceability on a specific level still
requires proof. These results do not identify the ordinary trace with an
integral over extensions of a representation to the full group.
