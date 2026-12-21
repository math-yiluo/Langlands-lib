# Comparison of the ordinary and split torus extensions

Let $F$ be a number field and $V$ the union of all infinite places and a
finite set $S$ of finite places. Use the rank-one split torus, trivial
central subgroups and characters, and the zero subgroup of the additive
height space $\mathbb R$. The calculations specialize the definitions in
`Ordinary.Global` using `SplitTorusProduct`.

The local group `LocalZero` consists of those selected coordinates with
logarithmic height zero. The homeomorphism `localZeroEquiv` identifies it
with `Slice`. In the whole product, `ProductZero` requires only the **sum**
of the two heights to vanish. The splitting of the logarithmic height
restricts the topological group isomorphism `placesEquiv` to `normOnePlaces`
from the norm-one idèles to `ProductZero`.

For a compactly supported continuous function $f$ on `Slice`, transport it
to `LocalZero` by `localTests`. Apply `Ordinary.adelicExtension` with the
compact open subgroup `awayCompact` and pull back along `normOnePlaces`.
The result `ordinaryExtension` equals `unramifiedExtension` pointwise.
Indeed, the complementary unit function is the indicator of `awayCompact`.
Outside the $S$-unit level it vanishes. On that level the first component
belongs to `LocalZero`, and extension by zero evaluates the local function
at the projected idèle.

`compactExtension` transports the split torus extension through the two
linear equivalences on compactly supported continuous functions. Its value
on every point of `ProductZero` agrees with `Ordinary.adelicExtension`
by `compactExtension_apply`. In particular the latter preserves continuity
and compact support in this setting, and the map is injective.

`integral_compactExtension` applies `integral_extension` from the module
`Ordinary.SplitTorusCoefficient` after transport back to norm-one
idèles. For a compact bound $K$ on the support of $f$, the diagonal integral
is a finite sum over the localizations of rational $S$-units in $K$. At each
such point the coefficient is the total mass of the given Borel measure on
the norm-one idèle class group, expressed by `μ.real Set.univ`. The formula
uses the same measure throughout, with the conventions of the Bochner
integral. For Haar measure the mass is finite and positive. No normalization
to probability is imposed.
