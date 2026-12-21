# Local distributions and the two ordered pure products

Arthur, *The Endoscopic Classification of Representations*, §4.2, p. 174,
(4.2.4)–(4.2.5), separates a place in each component distribution. His
§6.4, pp. 331–335, uses products on the same global test. See also Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, §5.2, pp. 106–108, and §7.4, pp. 203–208. The statement here
gives an algebraic construction of those products for the ordered local
models of `Simultaneous.Family`. It treats the two distributions separately.

## Source tests

Fix the finite place $p$ and write $D$ for the simultaneous family.
`PurePlaces` identifies the distinguished source group with the actual
local group at $p$. It enumerates the other places once each by
$(D.S\sqcup D.A)\sqcup D.W$, respecting finite and infinite places,
with topological group isomorphisms to the source groups in $D$. On
that index set `factor` pulls back the local source functions. For a test
$z$, `window z` consists of all auxiliary places, the infinite places and
exactly `z.extra` among the remaining finite places.

`Admissible` requires membership of the distinguished and complementary
functions in the slice spaces for the symmetric Hecke module. The latter
function is the product of the pulled-back functions at the projections
of the complementary point. Restrictedness says that only finitely many
factors there differ from one. `test` forms the adelic test by `prodAt`
using the given closure `Splits`. `Evaluates` expresses its pointwise
value as the product of the distinguished evaluation and the remaining
evaluations over every sufficiently large finite set containing `window z`.
The finite set can depend on the point.

## Local data and conclusion

For a parameter image $\psi$ let `index` map the simultaneous indices
into $\psi$'s component group. `LocalForms` specifies two complex linear
forms on functions on each local group at every component. It suffices to
use algebraic extensions of forms defined on subspaces of tests. For each
simultaneous index $i$, `Pair.Realizes` requires the operator form at
`index i` to give the trace of the localized model and the endoscopic form
to give the stable distribution on **every** matching target. These are
local identifications. Neither compares the two values. At components
outside the image of `index`, require both values on the remaining basic
functions to be one. In the image this normalization follows from `D.Inputs`.

`PureComponentFormsStatement` takes the finite abelian property, barred
centralizer, adjoint decomposition and root numbers as given. It constructs
`ComponentForms` with these data, the conclusions of `ComponentForms.Identities`
and the prescribed distinguished and complementary factors for all
components. The latter factors on each pure input are the finite products
of the local linear forms over `window z`. The conclusion `D.PureTerms`
uses the same component map and the actual adelic test just constructed.
The matched extra places occur on both sides. This yields the products
needed for summation. It leaves the summed identity and the local
realization hypotheses to be established in their respective applications.
