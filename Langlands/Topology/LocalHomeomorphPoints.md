# Points of the local-homeomorphism site

For a space `X` and a point `x : X`, `TopCat.LocalHomeomorphOver.point x`
is a point of the site of local homeomorphisms over `X`. The fibre of
`U → X` is the set of points of `U` above `x`. It is realized as morphisms
from the singleton at `x` in the ordinary topological slice. The functor
preserves finite limits, so its category of elements is cofiltered.
Opens of `X` cover each local homeomorphism via its local inverse charts.
Their fibres provide an initially small category of elements.

The joint-surjectivity criterion for covering sieves gives the point axiom.
Conversely, if a sieve lifts all fibre elements at all points of `X`, apply
this to each point of the domain at its image in `X`. The sieve is jointly
surjective and therefore covers. Mathlib's criterion for a conservative
family of points then shows that the resulting stalk functors jointly
detect isomorphisms.
