# Splitting the idèles at a finite set of places

Fix a number field $F$ and a finite set $S$ of finite places. The selected
places are $V=S\cup V_\infty$. In the split torus of rank one, `atPlaces`
projects an idèle to the product of the multiplicative groups over $V$.
The kernel `Away` models the idèles outside $V$, with its subgroup topology.

`insertAt` fills the complementary places with ones in the product model
of the $S$-unit idèles and applies the continuous assembly map. Projection
recovers the input. Dividing an idèle by this section of its projection
gives `awayPart`. These maps yield the topological group isomorphism
`placesEquiv`, with inverse $(x,w)\mapsto \operatorname{insertAt}(x)w$.

The subgroup `awayCompact` consists of the elements of `Away` which are
units at every place outside $V$. Its preimage under `awayPart` is the
open group of $S$-unit idèles. It is open by restriction to `Away`. Its
elements have full absolute value one, since their infinite coordinates
are one and all finite coordinates are units. Consequently `awayCompact`
is the image under `awayPart` of the fibre over the identity of the
projection `project` from the norm-one $S$-unit idèles. The compact
preimage theorem of `SplitTorusLocal` proves this fibre compact.

`logHeight` is the natural logarithm of the full idèlic absolute value,
written with values in `Multiplicative ℝ`. Its restrictions to the two
factors give `atHeight` and `awayHeight`. The product formula for these
restrictions follows from the inverse of `placesEquiv`. The second height
vanishes in additive notation on `awayCompact`. This shows that the slice
of `SplitTorusLocal` lies in the kernel of `atHeight`. Inserting ones gives
the reverse inclusion. These are direct consequences of the idèle and
$S$-unit constructions in the Library.
