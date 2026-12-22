# Label selection under the norm-one projection

Let $p:G(\mathbb A)\to N=G(\mathbb A)^1$ be the canonical projection, and
let $T$ be an ordinary `TraceTerm` for $N$. Inflation means precomposing
its action with $p$. `TraceTerm.inflatedPart hG T` sends an isotypic part
to the isotypic part of the inflated irreducible model chosen inside it.
The construction compares the label selection of `Ordinary.RadiusSelection`
with the adelic selection of `TwistedDiscrete.NormalizedDiscrete`.

First, for an arbitrary surjective homomorphism $q$, the invariant
submodules for an action and its pullback coincide. Applying this both to
the given submodule and to every closed submodule inside it proves
`irreducible_pullback_iff`. A unitary map intertwines the two restricted
actions after pullback exactly when it intertwines them before pullback,
by surjectivity. Thus the sets of equivalent irreducible copies coincide.
Taking the closed sum gives `isotypicPart_pullback`.

The projection $p$ is surjective because it is the identity on the
norm-one subgroup. The preceding comparison and `TraceTerm.part_model`
show that `inflatedPart` preserves the underlying submodule. Conversely,
any irreducible witness for an inflated isotypic part gives a witness for
a norm-one part with the same submodule. This proves surjectivity.

`UnitaryClass.ofModel_hasLabel` now gives `inflatedPart_mem_iff`. A part
belongs to the adelic selection for the level $L$, place set $V$ and
label $s$ exactly when its norm-one class satisfies `HasLabel hG L V s`.
`TraceTerm.selectedSpan_inflated` compares the two suprema by the maps
just described and takes their topological closures.
`TraceTerm.selectedSpan_of_projection` allows any adelic action agreeing
pointwise with the inflation. Both sides are submodules of the same
ambient Hilbert space.
